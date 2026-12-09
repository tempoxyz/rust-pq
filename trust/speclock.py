#!/usr/bin/env python3
"""Spec-surface lock: generate, check and explain drift of what a Lean development's theorems mean.

speclock (trust/Trust/Main.lean) reads the elaborated environment from the built .olean files and,
for every top-level theorem, hashes its kernel statement and the transitive closure of everything
the statement means (definitions, inductives, instances, the MiniRust semantics it is stated over),
separately from the proof-only closure. This script runs it (inside bubblewrap; it refuses to run without it),
writes a normalized golden file and compares a fresh run against the committed golden, saying
which theorem changed and which declaration made it change.

  speclock.py generate CONFIG OUT       run speclock, write normalized JSON
  speclock.py check CONFIG GOLDEN       regenerate and compare with GOLDEN (CI)
  speclock.py diff OLD NEW              compare two generated files
  speclock.py update CONFIG GOLDEN      regenerate GOLDEN after a reviewed change

Exit status: 0 no drift, 1 drift or policy failure, 2 usage or tool error.
"""
import argparse
import collections
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def normalize(doc):
    return json.dumps(doc, sort_keys=True, indent=1, ensure_ascii=False) + "\n"


def sandbox_prefix(repo, outdir):
    """bubblewrap: read-only filesystem, writable output directory only, no network; inside it the
    second tier (confine.py: Landlock and seccomp)."""
    confine = [sys.executable, os.path.join(HERE, "confine.py"), "--rw", outdir, "--"]
    if os.environ.get("SPECLOCK_NO_SANDBOX"):
        sys.stderr.write("speclock: SPECLOCK_NO_SANDBOX set, extracting without bubblewrap\n")
        return confine
    bwrap = shutil.which("bwrap")
    if not bwrap:
        sys.exit("speclock: bwrap not found; refusing to run without a sandbox "
                 "(set SPECLOCK_NO_SANDBOX=1 to override)")
    return [bwrap, "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc",
            "--tmpfs", "/tmp", "--bind", outdir, outdir,
            "--unshare-all", "--unshare-user", "--disable-userns", "--die-with-parent", "--new-session", "--chdir", repo, "--"] + confine


def generate(config, out, repo, exe=None, lake="lake"):
    exe = exe or os.path.join(HERE, ".lake", "build", "bin", "speclock")
    if not os.path.exists(exe):
        sys.exit(f"speclock: {exe} is not built (cd trust && lake build)")
    config = os.path.abspath(config)
    outdir = tempfile.mkdtemp(prefix="speclock-")
    raw = os.path.join(outdir, "raw.json")
    cmd = sandbox_prefix(repo, outdir) + [lake, "env", exe, config, raw]
    proc = subprocess.run(cmd, cwd=repo, stderr=subprocess.PIPE, text=True)
    sys.stderr.write("".join(l + "\n" for l in proc.stderr.splitlines()
                             if "not user-written" not in l))
    if not os.path.exists(raw):
        sys.exit(f"speclock: no output (exit {proc.returncode})")
    with open(raw) as f:
        doc = json.load(f)
    shutil.rmtree(outdir, ignore_errors=True)
    if out:
        with open(out, "w") as f:
            f.write(normalize(doc))
    return doc, proc.returncode


def reach_paths(new, old, root):
    """Breadth-first parents from root through project declarations' meaning deps (new and old
    graphs merged, so removed edges still explain a change)."""
    parents = {root: None}
    queue = collections.deque([root])
    while queue:
        n = queue.popleft()
        deps = set()
        for doc in (new, old):
            d = doc["decls"].get(n)
            if d:
                deps.update(d.get("deps", []))
        for m in sorted(deps):
            if m not in parents:
                parents[m] = n
                queue.append(m)
    return parents


def path_to(parents, n):
    p = []
    while n is not None:
        p.append(n)
        n = parents.get(n)
    return " -> ".join(reversed(p))


def diff(old, new, strict_proofs=False, out=sys.stdout):
    problems = 0
    notes = 0

    def problem(msg):
        nonlocal problems
        problems += 1
        print("DRIFT: " + msg, file=out)

    def note(msg):
        nonlocal notes
        notes += 1
        print("note: " + msg, file=out)

    for k in ("schema", "lean_version", "lean_githash"):
        if old.get(k) != new.get(k):
            problem(f"{k} changed: {old.get(k)} -> {new.get(k)}")
    for f in new.get("failures", []):
        problem("policy failure: " + f)
    # A theorem whose hypotheses have no satisfiability witness is a problem unless the golden
    # already records it as missing (reviewed debt): debt can shrink without review, never grow.
    debt = sorted(r for r, v in old["roots"].items() if v["vacuity"]["status"] == "missing")
    for r, v in sorted(new["roots"].items()):
        if v["vacuity"]["status"] in ("missing", "mismatch") and r not in debt:
            problem(f"theorem {r} has hypotheses without a satisfiability witness ({v['vacuity']['status']}): "
                    f"{v['vacuity'].get('detail', '')[:400]}")
    paid = [r for r in debt if r in new["roots"] and new["roots"][r]["vacuity"]["status"] != "missing"]
    if debt:
        note(f"{len(debt) - len(paid)} theorem(s) carry recorded vacuity debt (no witness yet; listed in the golden)")

    # Theorem shape (V4): a root that assumes the computation it is about succeeds (a hypothesis
    # pinning it to a success constructor) states partial correctness only. It is a problem unless
    # a reviewer accepted it by name with a reason (config shape_allow) or the golden already
    # records it as conditional: like vacuity debt, it can shrink without review, never grow.
    def conditional(v):
        s = v.get("shape")
        return bool(s) and not s["total"]
    shape_debt = {r for r, v in old["roots"].items() if conditional(v) and not v["shape"].get("reviewed")}
    for r, v in sorted(new["roots"].items()):
        if conditional(v) and not v["shape"].get("reviewed") and r not in shape_debt:
            prem = ", ".join(f"{p['name']} {p['assumes']}" for p in v["shape"]["success_premises"])
            problem(f"theorem {r} assumes success ({prem}); state the failure case or review it in shape_allow")
    for r in sorted(shape_debt):
        if r in new["roots"] and not conditional(new["roots"][r]):
            note(f"shape debt of {r} paid: it no longer assumes success")
    reviewed = sum(1 for v in new["roots"].values() if conditional(v) and v["shape"].get("reviewed"))
    if reviewed:
        note(f"{reviewed} theorem(s) assume success with a reviewed reason (shape_allow)")
    # a reviewed root's discharging theorems are part of its review, so their names and statements
    # are locked like the root's own
    for r, v in sorted(new["roots"].items()):
        o = old["roots"].get(r)
        if not o or not conditional(v):
            continue
        was = {d["name"]: d["statement_hash"] for d in (o.get("shape") or {}).get("discharged_by", [])}
        now = {d["name"]: d["statement_hash"] for d in v["shape"].get("discharged_by", [])}
        for d in sorted(set(was) - set(now)):
            problem(f"shape_allow: {r} is no longer discharged_by {d}, which the golden records")
        for d in sorted(set(now) - set(was)):
            problem(f"shape_allow: {r} is now discharged_by {d}, which the golden does not record")
        for d in sorted(set(was) & set(now)):
            if was[d] != now[d]:
                problem(f"shape_allow: statement of {d}, which discharges {r}, changed")

    od, nd = old["decls"], new["decls"]
    changed = {n for n in set(od) | set(nd)
               if (od.get(n) or {}).get("hash") != (nd.get(n) or {}).get("hash")}

    oroots, nroots = old["roots"], new["roots"]
    for r in sorted(set(oroots) - set(nroots)):
        problem(f"theorem {r} was removed from the spec surface")
    for r in sorted(set(nroots) - set(oroots)):
        problem(f"theorem {r} is new on the spec surface (review it, then update the golden):\n    {nroots[r]['statement']}")
    for r in sorted(set(oroots) & set(nroots)):
        o, n = oroots[r], nroots[r]
        if o["statement_hash"] != n["statement_hash"]:
            problem(f"statement of {r} changed:\n    was: {o['statement']}\n    now: {n['statement']}")
        if o["meaning_closure_hash"] != n["meaning_closure_hash"]:
            parents = reach_paths(new, old, r)
            hits = sorted(c for c in changed if c in parents and c != r)
            lines = []
            for c in hits:
                state = ("added" if c not in od else "removed" if c not in nd else "changed")
                lines.append(f"    {state} {(nd.get(c) or od.get(c))['kind']} {c}  (via {path_to(parents, c)})")
            if not hits:
                lines.append("    (changed declarations are reached only through libraries: "
                             + ", ".join(sorted(changed)[:20]) + ")")
            problem(f"meaning of {r} changed ({o['meaning_closure_size']} -> {n['meaning_closure_size']} declarations):\n" + "\n".join(lines))
        if o["axioms"] != n["axioms"]:
            problem(f"axioms of {r} changed: {o['axioms']} -> {n['axioms']}")
        ov, nv = o["vacuity"], n["vacuity"]
        if ov["status"] == "missing" and nv["status"] in ("witness", "auto"):
            note(f"vacuity debt of {r} paid: {nv['status']} {nv.get('witness') or ''}")
        elif (ov["status"], ov.get("witness")) != (nv["status"], nv.get("witness")):
            problem(f"satisfiability evidence of {r} changed: {ov['status']} -> {nv['status']} {nv.get('detail', '')}")
        if o["proof_hash"] != n["proof_hash"] or o["proof_closure_hash"] != n["proof_closure_hash"]:
            (problem if strict_proofs else note)(f"proof of {r} changed")

    oa = {a["name"]: a for a in old.get("flagged_decls", [])}
    na = {a["name"]: a for a in new.get("flagged_decls", [])}
    for n in sorted(set(na) - set(oa)):
        (note if na[n].get("generated") else problem)(f"new flagged declaration {n}: {na[n]['flags']} {na[n].get('generated') or ''}")
    if set(old.get("meaning_closure_compiled_overrides", [])) != set(new.get("meaning_closure_compiled_overrides", [])):
        added = sorted(set(new["meaning_closure_compiled_overrides"]) - set(old["meaning_closure_compiled_overrides"]))
        if added:
            note("meaning closure gained compiled overrides (implemented_by/extern): " + ", ".join(added[:20]))

    print(f"speclock: {len(nroots)} theorems, {problems} drift problem(s), {notes} note(s)", file=out)
    return problems


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("generate", "check", "update"):
        p = sub.add_parser(name)
        p.add_argument("config")
        p.add_argument("target")
        p.add_argument("--repo", default=os.getcwd())
        p.add_argument("--strict-proofs", action="store_true")
        p.add_argument("--keep", help="also write the fresh run here")
        p.add_argument("--report", help="check: also write rc and messages as JSON here")
        p.add_argument("--accept-vacuity-debt", action="store_true",
                       help="generate/update: record theorems without a witness as reviewed debt")
    p = sub.add_parser("diff")
    p.add_argument("old")
    p.add_argument("new")
    p.add_argument("--strict-proofs", action="store_true")
    a = ap.parse_args()
    if a.cmd == "diff":
        with open(a.old) as f:
            old = json.load(f)
        with open(a.new) as f:
            new = json.load(f)
        return 1 if diff(old, new, a.strict_proofs) else 0
    repo = os.path.abspath(a.repo)
    if a.cmd in ("generate", "update"):
        doc, rc = generate(a.config, a.keep, repo)
        for f in doc.get("failures", []):
            print("policy failure: " + f)
        if doc.get("vacuity_missing"):
            print(f"speclock: {doc.get('vacuity_missing')} theorem(s) without a satisfiability witness"
                  + (" (recorded as reviewed debt)" if a.accept_vacuity_debt else ""))
        bad = doc.get("failures") or (doc.get("vacuity_missing") and not a.accept_vacuity_debt)
        if bad:
            # a golden file is only written for a run that passes, so a refused run cannot leave
            # a weakened golden behind for someone to commit
            print(f"speclock: not writing {a.target}")
            return 1
        with open(a.target, "w") as f:
            f.write(normalize(doc))
        return 0
    with open(a.target) as f:
        old = json.load(f)
    new, rc = generate(a.config, a.keep, repo)
    import io
    buf = io.StringIO()
    problems = diff(old, new, a.strict_proofs, out=buf)
    sys.stdout.write(buf.getvalue())
    code = 1 if problems else 0
    if a.report:
        import hashlib
        with open(a.target, "rb") as f:
            gsha = hashlib.sha256(f.read()).hexdigest()
        with open(a.report, "w") as f:
            sys.path.insert(0, HERE)
            import taint
            rel = taint.env_relaxations(["SPECLOCK_NO_SANDBOX", "TRUST_SECCOMP"])
            if a.accept_vacuity_debt:
                rel.append(taint.flag("--accept-vacuity-debt", True, "theorems without a satisfiability witness accepted as debt"))
            json.dump({"rc": code, "problems": problems, "golden_sha256": gsha, "relaxations": rel,
                       "messages": buf.getvalue().splitlines()}, f, indent=1)
    return code


if __name__ == "__main__":
    sys.exit(main())
