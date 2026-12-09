#!/usr/bin/env python3
"""Write or verify a run receipt: one JSON file that binds a verification run to its inputs.

A receipt records, for one run of the trust pipeline:
  toolchain      Lean version and commit, SHA-256 of every binary the run executed
                 (lean, lake, leanexport, each replay checker), bubblewrap version
  rust           rustc -vV and the translator (generator/) tree and Cargo.lock hashes, when present
  repository     commit, branch, whether the tree is dirty and SHA-256 of the diff against HEAD
                 (tracked changes plus the content of untracked files under the trust inputs)
  inputs         SHA-256 of every Lean source the preflight reached (from its report), plus a
                 combined hash; lake-manifest.json and every Cargo.lock under the repo
  spec_surface   golden file SHA-256, root count, and a surface hash over the roots' statement
                 and meaning-closure hashes (proof hashes excluded, so proof-only changes keep it)
  axioms         axiom set the replay export contains
  results        preflight ok/violations, speclock check exit code and problems, every replay
                 checker's status and time
  trusted        what a reader still has to trust for the result to mean what it says
  reports_sha256 SHA-256 of each step report the receipt was built from
  taint_reasons  every relaxation the run used (taint.py): a sandbox switched off, a checker
                 subset, a lowered checker quorum, a supplied export, accepted vacuity debt, a
                 reused prepare, or a report that does not record its relaxations
  status         "failed" if a step failed, else "tainted" if taint_reasons is non-empty, else
                 "verified"; ok is true only for "verified"
  receipt_sha256 SHA-256 of the canonical JSON of everything above

verify fails unless status is "verified" with no taint reasons. Given --reports DIR it also
re-reads the step reports, checks their hashes and derives the taint reasons again, so a receipt
re-sealed with its reasons removed fails against the reports it names.

verify re-derives every input hash from the working tree and checks the receipt's own hash, so a
receipt cannot be edited, or reused for a different tree, without failing.
"""
import argparse
import datetime
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
SCHEMA = "receipt/2"
import taint  # noqa: E402  (trust/taint.py)
HERE = os.path.dirname(os.path.abspath(__file__))
# run outputs are not inputs: the receipt itself is written under trust/out
OUTPUT_DIRS = ("trust/out/", "trust/evidence/", "trust/.lake/")


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def canon(doc):
    return json.dumps(doc, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def sh(argv, cwd=None):
    try:
        p = subprocess.run(argv, cwd=cwd, capture_output=True, text=True, timeout=120)
        return p.returncode, p.stdout.strip()
    except (OSError, subprocess.TimeoutExpired) as e:
        return -1, str(e)


def git(repo, *args):
    rc, out = sh(["git", "-C", repo, *args])
    return out if rc == 0 else None


def repo_state(repo, extra_untracked):
    head = git(repo, "rev-parse", "HEAD")
    # porcelain paths are relative to the work-tree root, which is above REPO when the Lean
    # project is a subdirectory (rust-pq/lean)
    top = git(repo, "rev-parse", "--show-toplevel") or repo
    branch = git(repo, "rev-parse", "--abbrev-ref", "HEAD")
    # committed evidence is rewritten by every run, so outputs are left out of the tracked diff too
    excl = [":(top,exclude)" + d.rstrip("/") for d in OUTPUT_DIRS]
    p = subprocess.run(["git", "-C", repo, "diff", "--binary", "HEAD", "--", *excl], capture_output=True)
    diff = p.stdout
    status = git(repo, "status", "--porcelain=v1", "--untracked-files=all") or ""
    untracked = sorted(l[3:] for l in status.splitlines()
                       if l.startswith("?? ") and not any(l[3:].startswith(x) for x in OUTPUT_DIRS))
    h = hashlib.sha256(diff)
    listed = []
    for rel in untracked:
        if any(rel.startswith(x) for x in OUTPUT_DIRS):
            continue
        if extra_untracked and not any(rel == d or rel.startswith(d.rstrip("/") + "/") for d in extra_untracked):
            continue
        full = os.path.join(top, rel)
        if os.path.isfile(full) and "/.lake/" not in "/" + rel and "__pycache__" not in rel:
            fh = sha256_file(full)
            h.update(("\0" + rel + "\0" + fh).encode())
            listed.append(rel)
    return {
        "commit": head,
        "branch": branch,
        "dirty": bool(diff) or bool(untracked),
        "tracked_diff_sha256": sha256_bytes(diff),
        "worktree_delta_sha256": h.hexdigest(),
        "untracked_files_hashed": len(listed),
        "untracked_dirs": extra_untracked,
    }


def toolchain(bin_dir):
    lean = os.path.join(bin_dir, "lean")
    _, ver = sh([lean, "--version"])
    _, githash = sh([lean, "--githash"])
    bins = {}
    for name in ["lean", "lake", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin",
                 "con-leche", "con-ron", "lean4lean", "con-pastel"]:
        p = os.path.join(bin_dir, name)
        bins[name] = sha256_file(p) if os.path.isfile(p) else None
    libdir = os.path.join(os.path.dirname(bin_dir.rstrip("/")), "lib", "lean")
    for name in ["libleanshared.so", "libleanshared_1.so", "libleanshared_2.so", "libInit_shared.so", "libLake_shared.so"]:
        p = os.path.join(libdir, name)
        bins["lib/lean/" + name] = sha256_file(p) if os.path.isfile(p) else None
    bw = shutil.which("bwrap")
    _, bwv = sh([bw, "--version"]) if bw else (1, None)
    return {"lean_version": ver, "lean_githash": githash, "binaries_sha256": bins,
            "bwrap": {"path": bw, "version": bwv, "sha256": sha256_file(bw) if bw else None}}


def rust_info(repo, translator_dir):
    rc, vv = sh(["rustc", "-vV"])
    info = {"rustc_vV": vv if rc == 0 else None}
    if translator_dir:
        tdir = os.path.join(repo, translator_dir)
        info["translator_dir"] = translator_dir
        info["translator_tree"] = git(repo, "rev-parse", "HEAD:" + translator_dir)
        info["translator_last_commit"] = git(repo, "log", "-1", "--format=%H", "--", translator_dir)
        lock = os.path.join(tdir, "Cargo.lock")
        info["translator_cargo_lock_sha256"] = sha256_file(lock) if os.path.isfile(lock) else None
        tc = os.path.join(tdir, "rust-toolchain.toml")
        info["translator_rust_toolchain_sha256"] = sha256_file(tc) if os.path.isfile(tc) else None
    return info


def cargo_locks(repo):
    out = {}
    ls = git(repo, "ls-files", "*Cargo.lock") or ""
    for rel in sorted(ls.splitlines()):
        full = os.path.join(repo, rel)
        if os.path.isfile(full):
            out[rel] = sha256_file(full)
    return out


def inputs(repo, preflight_report):
    files = {}
    for rel, meta in sorted(preflight_report["files"].items()):
        full = os.path.join(repo, rel)
        files[rel] = sha256_file(full) if os.path.isfile(full) else None
    combined = sha256_bytes(canon(files))
    manifest = os.path.join(repo, "lake-manifest.json")
    lakefile = None
    for name in ["lakefile.toml", "lakefile.lean"]:
        if os.path.isfile(os.path.join(repo, name)):
            lakefile = {name: sha256_file(os.path.join(repo, name))}
    return {"lean_sources": files, "lean_sources_sha256": combined,
            "lake_manifest_sha256": sha256_file(manifest) if os.path.isfile(manifest) else None,
            "lakefile_sha256": lakefile, "cargo_locks": cargo_locks(repo)}


def spec_surface(golden_path):
    g = json.load(open(golden_path))
    surface = {r: {"statement": v["statement_hash"], "meaning": v["meaning_closure_hash"],
                   "axioms": v.get("axioms", []), "vacuity": v.get("vacuity", {}).get("status")}
               for r, v in sorted(g["roots"].items())}
    return {"golden_sha256": sha256_file(golden_path), "root_count": len(surface),
            "meaning_decls": len(g.get("decls", {})), "surface_sha256": sha256_bytes(canon(surface)),
            "golden_lean_githash": g.get("lean_githash")}


TRUSTED = [
    "At least one replay checker that accepted is correct (the run needs no rejection and two or more independent acceptances), and leanexport writes the environment the build produced.",
    "The golden spec-surface file was reviewed: its statements and meaning closures say what is intended. The lock only detects change.",
    "The MiniRust semantics in the meaning closure (Machine, Memory, TB*) model Rust as intended; differential tests against rustc and Miri measure this, they do not prove it.",
    "The translator (generator/) and the Rust toolchain recorded under rust produced the generated Lean modules from the stated Rust; translation is checked by differential tests, not proved.",
    "bubblewrap and the Linux kernel isolate elaboration and replay (no network, read-only inputs).",
    "The trust scripts (speclock.py, preflight.py, replay.py, receipt.py and the speclock executable) whose SHA-256 is recorded here.",
    "Reviewed preflight exceptions listed in the policy, each pinned to a file SHA-256.",
]


def trusted_list(project):
    """config/PROJECT.trusted.json when the project states its own assumptions, else TRUSTED."""
    p = os.path.join(HERE, "config", f"{project}.trusted.json")
    if os.path.isfile(p):
        with open(p) as f:
            return json.load(f)
    return TRUSTED


def scripts():
    out = {}
    for rel in ["speclock.py", "preflight.py", "replay.py", "receipt.py", "taint.py", "confine.py", "Trust/Hash.lean", "Trust/Main.lean",
                "Trust/Sha256.lean", "Trust/SatGoal.lean", "ci.sh", "sandbox.sh"]:
        p = os.path.join(HERE, rel)
        if os.path.isfile(p):
            out[rel] = sha256_file(p)
    exe = os.path.join(HERE, ".lake/build/bin/speclock")
    if os.path.isfile(exe):
        out[".lake/build/bin/speclock"] = sha256_file(exe)
    return out


def report_hashes(a):
    out = {"preflight": sha256_file(a.preflight)}
    if a.replay:
        out["replay"] = sha256_file(a.replay)
    if a.speclock_check:
        out["speclock_check"] = sha256_file(a.speclock_check)
    for i, p in enumerate(a.difftest or []):
        out[f"difftest_{i}"] = sha256_file(p)
    return out


def taint_reasons(pre, chk, rep, diffs, environ):
    """Every relaxation behind this run, from the receipt writer's environment and each report."""
    out = [f"receipt: env {r['name']}={r['value']}: {r['effect']}" for r in taint.env_relaxations(environ=environ)]
    out += taint.reasons("preflight", pre)
    if chk is None:
        out.append("speclock: no spec-surface check bound to the receipt")
    out += taint.reasons("speclock", chk)
    if rep is None:
        out.append("replay: no kernel replay bound to the receipt")
    out += taint.reasons("replay", rep)
    for i, d in enumerate(diffs):
        out += taint.reasons(f"difftest[{d.get('mode', i)}]", d)
    return out


def build(a):
    repo = os.path.abspath(a.repo)
    pre = json.load(open(a.preflight))
    rep = json.load(open(a.replay)) if a.replay else None
    chk = json.load(open(a.speclock_check)) if a.speclock_check else None
    policy_path = a.policy
    doc = {
        "schema": SCHEMA,
        "project": a.project,
        "created_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "host": {"system": platform.system(), "machine": platform.machine(), "release": platform.release()},
        "toolchain": toolchain(a.toolchain_bin),
        "rust": rust_info(repo, a.translator_dir),
        "repository": repo_state(repo, a.untracked_dirs.split(",") if a.untracked_dirs else None),
        "inputs": inputs(repo, pre),
        "spec_surface": spec_surface(a.golden),
        "axioms": rep["axioms"] if rep else None,
        "results": {
            "preflight": {"ok": pre["ok"], "files": len(pre["files"]), "violations": len(pre["violations"]),
                          "exceptions_used": sorted(pre.get("exceptions_used", {})),
                          "policy_sha256": sha256_file(policy_path),
                          "policy_matches_report": json.load(open(policy_path)) == pre["policy"]},
            "speclock": chk,
            "replay": None if not rep else {
                "ok": rep["ok"], "export_sha256": rep.get("export", {}).get("sha256"),
                "independent_accepts": rep.get("independent_accepts"),
                "checkers": {k: {"status": v["status"], "seconds": v.get("seconds"), "independent": v["independent"]}
                             for k, v in sorted(rep["checkers"].items())}},
        },
        "sandbox": {"builds": os.environ.get("TRUST_SANDBOX", "on"), "second_tier": os.environ.get("TRUST_SECCOMP", "on"),
                    "tool": "bubblewrap (trust/sandbox.sh): read-only /, writable .lake only, --unshare-all (no network); "
                            "second tier (trust/confine.py): seccomp filter and Landlock write ruleset"},
        "trust_scripts_sha256": scripts(),
        "trusted": trusted_list(a.project),
    }
    diffs = [json.load(open(p)) for p in (a.difftest or [])]
    doc["reports_sha256"] = report_hashes(a)
    doc["taint_reasons"] = taint_reasons(pre, chk, rep, diffs, os.environ)
    passed = (pre["ok"] and json.load(open(policy_path)) == pre["policy"] and (chk is None or chk.get("rc") == 0)
              and (rep is None or rep["ok"]))
    doc["status"] = "failed" if not passed else "tainted" if doc["taint_reasons"] else "verified"
    doc["ok"] = doc["status"] == "verified"
    doc["receipt_sha256"] = sha256_bytes(canon(doc))
    return doc


def verify(a):
    doc = json.load(open(a.receipt))
    problems = []
    claimed = doc.pop("receipt_sha256", None)
    if claimed != sha256_bytes(canon(doc)):
        problems.append("receipt_sha256 does not match the receipt's content")
    repo = os.path.abspath(a.repo)
    for rel, h in doc["inputs"]["lean_sources"].items():
        full = os.path.join(repo, rel)
        now = sha256_file(full) if os.path.isfile(full) else None
        if now != h:
            problems.append(f"source {rel} changed since the receipt")
    for rel, h in doc["inputs"]["cargo_locks"].items():
        full = os.path.join(repo, rel)
        if (sha256_file(full) if os.path.isfile(full) else None) != h:
            problems.append(f"lockfile {rel} changed since the receipt")
    if a.golden and spec_surface(a.golden)["surface_sha256"] != doc["spec_surface"]["surface_sha256"]:
        problems.append("spec surface differs from the receipt")
    st = repo_state(repo, doc["repository"].get("untracked_dirs"))
    if st["commit"] != doc["repository"]["commit"]:
        problems.append(f"repository is at {st['commit']}, receipt was made at {doc['repository']['commit']}")
    elif st["worktree_delta_sha256"] != doc["repository"]["worktree_delta_sha256"]:
        problems.append("working tree differs from the receipt's (uncommitted changes added, removed or edited)")
    tc = toolchain(a.toolchain_bin)
    for k, v in doc["toolchain"]["binaries_sha256"].items():
        if tc["binaries_sha256"].get(k) != v:
            problems.append(f"toolchain binary {k} differs from the receipt")
    if doc.get("schema") != SCHEMA:
        problems.append(f"receipt schema {doc.get('schema')} is not {SCHEMA} (it predates taint recording)")
    sb = doc.get("sandbox") or {}
    if sb.get("builds") != "on" or sb.get("second_tier") != "on":
        problems.append(f"receipt records sandbox builds={sb.get('builds')} second_tier={sb.get('second_tier')}, not both on")
    if doc.get("taint_reasons"):
        problems.append("receipt is tainted: " + "; ".join(doc["taint_reasons"]))
    if doc.get("status") == "failed" or not doc.get("ok"):
        problems.append("receipt records a failed run")
    elif doc.get("status") != "verified":
        problems.append(f"receipt records a {doc.get('status')} run, not a verified one")
    if a.reports:
        names = {"preflight": "preflight.json", "replay": "replay.json", "speclock_check": "speclock-check.json"}
        loaded = {}
        for k, h in sorted(doc.get("reports_sha256", {}).items()):
            fn = names.get(k)
            if fn is None:
                problems.append(f"report {k} cannot be re-read from --reports (only {', '.join(sorted(names))})")
                continue
            p = os.path.join(a.reports, fn)
            if not os.path.isfile(p) or sha256_file(p) != h:
                problems.append(f"report {fn} in {a.reports} is not the one the receipt was built from")
                continue
            loaded[k] = json.load(open(p))
        if "preflight" in loaded:
            again = taint_reasons(loaded["preflight"], loaded.get("speclock_check"), loaded.get("replay"), [], {})
            env_part = [r for r in doc.get("taint_reasons", []) if r.startswith("receipt: env ")]
            if sorted(again) != sorted(r for r in doc.get("taint_reasons", []) if r not in env_part):
                problems.append("taint reasons derived from the reports differ from the receipt's: " + "; ".join(again))
    for p in problems:
        print("receipt: " + p)
    ok = not problems
    print("receipt: verified" if ok else f"receipt: {len(problems)} problem(s)")
    return 0 if ok else 1


def toolchain_check(a):
    """Fail closed unless every binary the run executes matches the reviewed lock."""
    lock = json.load(open(a.lock))
    now = toolchain(a.toolchain_bin)
    problems = []
    if now["lean_githash"] != lock["lean_githash"]:
        problems.append(f"lean commit {now['lean_githash']} is not the locked {lock['lean_githash']}")
    for name, want in sorted(lock["binaries_sha256"].items()):
        got = now["binaries_sha256"].get(name)
        if got != want:
            problems.append(f"{name}: sha256 {got} is not the locked {want}")
    for p in problems:
        print("toolchain: " + p)
    print("toolchain: matches lock" if not problems else f"toolchain: {len(problems)} mismatch(es)")
    return 0 if not problems else 1


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    w = sub.add_parser("write")
    w.add_argument("--project", required=True)
    w.add_argument("--repo", required=True)
    w.add_argument("--golden", required=True)
    w.add_argument("--preflight", required=True, help="preflight report JSON")
    w.add_argument("--policy", required=True, help="preflight policy JSON the report was made with")
    w.add_argument("--replay", help="replay result JSON")
    w.add_argument("--speclock-check", help="JSON with rc and problems of the speclock check")
    w.add_argument("--translator-dir")
    w.add_argument("--difftest", action="append", help="difftest summary JSON to bind (repeatable)")
    w.add_argument("--untracked-dirs", default="trust", help="comma-separated untracked dirs to hash")
    w.add_argument("--toolchain-bin", default=os.path.dirname(shutil.which("lean") or "/usr/bin/lean"))
    w.add_argument("--out", required=True)
    v = sub.add_parser("verify")
    v.add_argument("receipt")
    v.add_argument("--repo", required=True)
    v.add_argument("--golden")
    v.add_argument("--reports", help="directory with the step reports; re-derive taint from them")
    v.add_argument("--toolchain-bin", default=os.path.dirname(shutil.which("lean") or "/usr/bin/lean"))
    t = sub.add_parser("toolchain-check")
    t.add_argument("--lock", required=True)
    t.add_argument("--toolchain-bin", default=os.path.dirname(shutil.which("lean") or "/usr/bin/lean"))
    t.add_argument("--write", action="store_true", help="write the lock from the current toolchain")
    a = ap.parse_args()
    if a.cmd == "toolchain-check":
        if a.write:
            tc = toolchain(a.toolchain_bin)
            json.dump({"lean_version": tc["lean_version"], "lean_githash": tc["lean_githash"],
                       "binaries_sha256": {k: v for k, v in tc["binaries_sha256"].items() if v}},
                      open(a.lock, "w"), indent=1, sort_keys=True)
            print(f"toolchain: wrote {a.lock}")
            return 0
        return toolchain_check(a)
    if a.cmd == "write":
        doc = build(a)
        with open(a.out, "w") as f:
            json.dump(doc, f, indent=1, sort_keys=True)
            f.write("\n")
        print(f"receipt: wrote {a.out} status={doc['status']} ok={doc['ok']} sha256={doc['receipt_sha256']}")
        for r in doc["taint_reasons"]:
            print("receipt: tainted: " + r)
        return 0 if doc["ok"] else 1
    return verify(a)


if __name__ == "__main__":
    sys.exit(main())
