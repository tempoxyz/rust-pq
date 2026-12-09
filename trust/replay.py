#!/usr/bin/env python3
"""Replay the spec roots and everything they depend on through independent kernels.

1. Export: leanexport writes the roots of a speclock golden file (and the theorems their
   shape_allow entries are discharged_by) and their whole dependency
   closure (definitions, theorems with proofs, inductives, axioms) to NDJSON. The export runs
   inside bubblewrap with the project read-only, so building or loading .olean files cannot write
   anywhere but the output directory.
2. Replay: every available checker re-checks the export from scratch, each in its own sandbox
   with no network and only the export and the toolchain readable:
     leanchecker            Lean's C++ kernel, fresh process, from the export
     leanchecker-paranoid   the same kernel with every optional shortcut off
     nanoda                 independent kernel in Rust
     con-leche              independent kernel in Lean with a mechanised no-proof-of-False theorem
     con-ron                port of con-leche to Rust
     lean4lean              Lean kernel reimplemented in Lean (run; recorded as unavailable when it
                            cannot read this toolchain's files)
     con-pastel             optional CakeML build of con-leche; unavailable unless a binary is
                            placed in the toolchain (see TRUST.md, Lean trust)
3. Axioms: the export's axiom records are listed by name; anything outside propext,
   Classical.choice and Quot.sound fails the run.

A run passes only if the export succeeds, the axiom set is standard and at least --min-checkers
independent checkers (default 2, besides leanchecker) accept. Any checker that rejects fails the
run; a checker that cannot start is recorded as unavailable, never as accepting.
"""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHECKERS = [
    # name, independent of Lean's C++ kernel, argv builder
    ("leanchecker", False, lambda b, e, c: [f"{b}/leanchecker", "--silent", "--from-export", e]),
    ("leanchecker-paranoid", False, lambda b, e, c: [f"{b}/leanchecker-paranoid", "--silent", "--from-export", e]),
    ("nanoda", True, lambda b, e, c: [f"{b}/nanoda_bin", c]),
    ("con-leche", True, lambda b, e, c: [f"{b}/con-leche", "--verified", e]),
    ("con-ron", True, lambda b, e, c: [f"{b}/con-ron", "--verified", e]),
    ("lean4lean", True, lambda b, e, c: [f"{b}/lean4lean", "--import", e]),
    # Optional: CakeML build of con-leche (github.com/flamingoponderado/con-pastel). Not required: upstream marks it
    # deprecated, its CakeML semantics port is unreviewed, and a build needs ~30 GB of heap. When a
    # binary is placed in the toolchain it runs like the others and its hash enters the receipt.
    ("con-pastel", True, lambda b, e, c: [f"{b}/con-pastel", e]),
]


DEFAULT_MIN_CHECKERS = 2

def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def bwrap(argv, ro=(), rw=(), cwd="/"):
    confine = [sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)), "confine.py")]
    for p in rw:
        confine += ["--rw", p]
    argv = confine + ["--"] + argv
    if os.environ.get("TRUST_NO_SANDBOX"):
        return argv
    cmd = ["bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp"]
    for p in ro:
        cmd += ["--ro-bind", p, p]
    for p in rw:
        cmd += ["--bind", p, p]
    cmd += ["--unshare-all", "--unshare-user", "--disable-userns", "--die-with-parent", "--new-session", "--chdir", cwd, "--"]
    return cmd + argv


def run(argv, timeout, stdout=None, env=None):
    t = time.time()
    try:
        p = subprocess.run(argv, stdout=stdout or subprocess.PIPE, stderr=subprocess.PIPE,
                           timeout=timeout, env=env)
        rc, err = p.returncode, p.stderr.decode(errors="replace")
        out = "" if stdout else p.stdout.decode(errors="replace")
    except subprocess.TimeoutExpired:
        rc, out, err = "timeout", "", ""
    except OSError as e:
        rc, out, err = "cannot-start", "", str(e)
    return rc, round(time.time() - t, 1), out, err


def tail(s, n=1500):
    return s if len(s) <= n else "..." + s[-n:]


def axioms_in_export(path):
    names, axioms = {0: ""}, []
    with open(path) as f:
        for line in f:
            if line.startswith('{"in"'):
                r = json.loads(line)
                pre = names.get(r.get("str", r.get("num", {})).get("pre", 0), "?")
                part = r["str"]["str"] if "str" in r else str(r["num"]["i"])
                names[r["in"]] = part if not pre else pre + "." + part
            elif line.startswith('{"axiom"'):
                axioms.append(json.loads(line)["axiom"]["name"])
    return sorted(names.get(a, f"<name {a}>") for a in axioms)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--golden", required=True, help="speclock golden JSON (roots and imports)")
    ap.add_argument("--repo", default=os.getcwd())
    ap.add_argument("--toolchain-bin", default=os.path.dirname(shutil.which("lean") or "/usr/bin/lean"))
    ap.add_argument("--out", required=True, help="result JSON")
    ap.add_argument("--keep-export", help="also keep the NDJSON export here")
    ap.add_argument("--timeout", type=int, default=3600)
    ap.add_argument("--min-checkers", type=int, default=DEFAULT_MIN_CHECKERS)
    ap.add_argument("--only", help="comma-separated checker names")
    ap.add_argument("--from-export", help="check this NDJSON export instead of exporting the golden roots")
    a = ap.parse_args()
    if not os.environ.get("TRUST_NO_SANDBOX") and not shutil.which("bwrap"):
        print("replay: bwrap not found; refusing to run without a sandbox "
              "(set TRUST_NO_SANDBOX=1 to override)", file=sys.stderr)
        return 125
    repo, binp = os.path.abspath(a.repo), os.path.abspath(a.toolchain_bin)
    with open(a.golden) as f:
        g = json.load(f)
    roots, imports = sorted(g["roots"]), g["imports"]
    # theorems named in shape_allow discharged_by are replayed with the roots: a conditional root's
    # review rests on them, so they get the same kernels
    discharging = sorted({d["name"] for v in g["roots"].values() if isinstance(v, dict)
                          for d in (v.get("shape") or {}).get("discharged_by", [])} - set(roots))
    roots = sorted(set(roots) | set(discharging))
    work = tempfile.mkdtemp(prefix="replay-")
    export = os.path.join(work, "export.ndjson")
    import taint  # next to this script, which Python puts first on sys.path
    rel = taint.env_relaxations(["TRUST_NO_SANDBOX", "TRUST_SECCOMP"])
    if a.only:
        rel.append(taint.flag("--only", a.only, "only the named checkers ran"))
    if a.min_checkers < DEFAULT_MIN_CHECKERS:
        rel.append(taint.flag("--min-checkers", a.min_checkers,
                              f"fewer than {DEFAULT_MIN_CHECKERS} independent checkers required to accept"))
    if a.from_export:
        rel.append(taint.flag("--from-export", a.from_export, "checked a supplied export instead of exporting the golden roots"))
    result = {"schema": "kernel-replay/1", "golden": os.path.relpath(os.path.abspath(a.golden), repo),
              "relaxations": rel,
              "golden_sha256": sha256_file(a.golden), "roots": len(roots) - len(discharging),
              "discharging_theorems": len(discharging), "checkers": {}}
    lake = os.path.join(binp, "lake")
    if a.from_export:
        shutil.copyfile(a.from_export, export)
        rc, secs, err = 0, 0, ""
        result["export_source"] = os.path.abspath(a.from_export)
    else:
        with open(export, "wb") as out:
            rc, secs, _, err = run(bwrap([lake, "env", os.path.join(binp, "leanexport")] + imports + ["--"] + roots,
                                         rw=[work], cwd=repo), a.timeout, stdout=out)
    result["export"] = {"rc": rc, "seconds": secs, "stderr": tail(err)}
    if rc != 0:
        result["ok"] = False
        json.dump(result, open(a.out, "w"), indent=1, sort_keys=True)
        print(f"replay: export failed ({rc})\n{tail(err)}", file=sys.stderr)
        return 1
    result["export"].update(sha256=sha256_file(export), bytes=os.path.getsize(export),
                            lines=sum(1 for _ in open(export, "rb")))
    axs = axioms_in_export(export)
    result["axioms"] = axs
    result["nonstandard_axioms"] = [x for x in axs if x not in STANDARD_AXIOMS]
    cfg = os.path.join(work, "nanoda.json")
    with open(cfg, "w") as f:
        json.dump({"use_stdin": False, "export_file_path": export, "permitted_axioms": sorted(STANDARD_AXIOMS),
                   "unpermitted_axiom_hard_error": True, "num_threads": 4,
                   "nat_extension": True, "string_extension": True}, f)
    only = set(a.only.split(",")) if a.only else None
    independent_ok = 0
    rejected = []
    for name, indep, argv in CHECKERS:
        if only and name not in only:
            continue
        exe = argv(binp, export, cfg)[0]
        if not os.path.exists(exe):
            result["checkers"][name] = {"status": "unavailable", "independent": indep,
                                        "detail": "not in toolchain"}
            continue
        env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
        rc, secs, out, err = run(bwrap(argv(binp, export, cfg), ro=[work], cwd=work), a.timeout, env=env)
        text = out + err
        if rc == 0:
            status = "accepted"
            independent_ok += indep
        elif "incompatible header" in text or rc == "cannot-start":
            status = "unavailable"
        elif text.startswith("bwrap:"):
            status = "sandbox-error"
            rejected.append(name)
        else:
            status = "rejected"
            rejected.append(name)
        result["checkers"][name] = {"status": status, "rc": rc, "seconds": secs, "independent": indep,
                                    "output_tail": tail(text)}
        print(f"replay: {name}: {status} ({rc}, {secs}s)", file=sys.stderr)
    result["independent_accepts"] = independent_ok
    result["ok"] = (not rejected and not result["nonstandard_axioms"]
                    and result["checkers"].get("leanchecker", {}).get("status") in ("accepted", None)
                    and independent_ok >= a.min_checkers)
    if a.keep_export:
        shutil.move(export, a.keep_export)
    shutil.rmtree(work, ignore_errors=True)
    with open(a.out, "w") as f:
        json.dump(result, f, indent=1, sort_keys=True)
        f.write("\n")
    print(f"replay: axioms {axs}; independent accepts {independent_ok}; ok={result['ok']}", file=sys.stderr)
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
