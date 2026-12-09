#!/usr/bin/env python3
"""Spec-weakening mutations for rust-pq lean/, built for real in a scratch copy and checked against
the committed golden file.

The scratch copy holds lean/ (sources and build output), the trust/ sources it builds from
(Trust/SatGoal.lean, the witnesses) and links to the shared package cache and .tools, so a case only
rebuilds what its edit reaches. Each case edits the copy the way someone weakening a statement would,
keeping every proof compiling, rebuilds every library, then runs preflight and speclock check with
the guards and golden file of this tree. A case passes when the step it names rejects the change and
the report names the changed theorem or definition; a build failure counts only where the case says
so (a satisfiability witness that stopped typechecking).

  semantic.py OUT.json        (MUT_ONLY=R01,R02 to run some cases)
"""
import json
import os
import re
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
TRUST = os.path.dirname(HERE)
ROOT = os.path.dirname(TRUST)
LEAN = os.path.join(ROOT, "lean")
# MUT_PROJECT=lean-hw runs the lean-hw cases instead: the copy then holds lean-hw/ with its build
# output and the lean/ sources it compiles in place
PROJECT = os.environ.get("MUT_PROJECT", "lean")
assert PROJECT in ("lean", "lean-hw"), PROJECT
SCRATCH = os.path.expanduser(os.environ.get("MUT_SCRATCH", "~/work/mutwork-" + ("rpq" if PROJECT == "lean" else "hw")))
CONFIG = os.path.join(TRUST, "config", PROJECT + ".json")
GOLDEN = os.path.join(TRUST, "golden", PROJECT + ".json")
POLICY = os.path.join(TRUST, "config", PROJECT + ".preflight.json")

C128 = "lean/Slhdsa/Compat128.lean"
OLD128 = "lean/Spec/Old128.lean"
WIT = "trust/witnesses/SpecWitness/Singles.lean"


def rep(old, new):
    def f(t):
        assert t.count(old) == 1, f"anchor found {t.count(old)} times: {old[:80]!r}"
        return t.replace(old, new)
    return f


def cut(start, end):
    """Delete from start up to and including end."""
    def f(t):
        i = t.index(start)
        j = t.index(end, i) + len(end)
        return t[:i] + t[j:]
    return f


KEYOK_OLD = """    (sk : Array U8 64#usize) (pk : Array U8 32#usize) (h : sets.sha2_128s.keygen seeds sk0 pk0 = ok (sk, pk)), Spec128.KeyOk (bytes sk.val) ∧ bytes pk.val = Spec128.skPk (bytes sk.val) ∧ sets.sha2_128s.public_key sk = ok pk := by
  rw [← Spec128.skPk_eq, ← Spec128.KeyOk_eq]; exact slhdsa.sha2_128s.api_keygen_keyOk
"""
KEYOK_NEW = """    (sk : Array U8 64#usize) (pk : Array U8 32#usize) (h : sets.sha2_128s.keygen seeds sk0 pk0 = ok (sk, pk)), Spec128.KeyOk (bytes sk.val) ∧ bytes pk.val = Spec128.skPk (bytes sk.val) := by
  intro seeds sk0 pk0 sk pk h
  have H : Spec128.KeyOk (bytes sk.val) ∧ bytes pk.val = Spec128.skPk (bytes sk.val) ∧ sets.sha2_128s.public_key sk = ok pk := by
    revert seeds sk0 pk0 sk pk h
    rw [← Spec128.skPk_eq, ← Spec128.KeyOk_eq]; exact slhdsa.sha2_128s.api_keygen_keyOk
  exact ⟨H.1, H.2.1⟩
"""
VI_STMT = """∀ (m sig : Slice U8) (pk : Array U8 32#usize)
    (hm : Room m.length 152), sets.sha2_128s.slh_verify_internal m sig pk =
      ok (Spec128.slhVerifyInternal (bytes m.val) (bytes sig.val) (bytes pk.val))"""
VI_OLD = "theorem verify_internal_correct :\n    " + VI_STMT + """ := by
  rw [← Spec128.slhVerifyInternal_eq]; exact slhdsa.sha2_128s.verify_internal_correct
"""
VI_NEW = """theorem verify_internal_correct :
    ∀ (m sig : Slice U8) (pk : Array U8 32#usize)
    (hm : Room m.length 152) (hz : (0 : Nat) = 1), sets.sha2_128s.slh_verify_internal m sig pk =
      ok (Spec128.slhVerifyInternal (bytes m.val) (bytes sig.val) (bytes pk.val)) := by
  have H : """ + VI_STMT + """ := by
    rw [← Spec128.slhVerifyInternal_eq]; exact slhdsa.sha2_128s.verify_internal_correct
  intro m sig pk hm _
  exact H m sig pk hm
"""
VI_WIT = """theorem Witness.slhdsa.compat128.verify_internal_correct :
    speclock_goal% slhdsa.compat128.verify_internal_correct := ⟨e0, e0, default, room0 _⟩
"""
V_PROOF = "  rw [← Spec128.slhVerify_eq]; exact slhdsa.sha2_128s.verify_correct\n"

def drop_allow(root):
    def f(cfg):
        cfg = json.loads(json.dumps(cfg))
        del cfg["shape_allow"][root]
        return cfg
    return f


def drop_discharge(root, name):
    def f(cfg):
        cfg = json.loads(json.dumps(cfg))
        cfg["shape_allow"][root]["discharged_by"].remove(name)
        return cfg
    return f


def rename_discharge(root, old, new):
    def f(cfg):
        cfg = json.loads(json.dumps(cfg))
        d = cfg["shape_allow"][root]["discharged_by"]
        d[d.index(old)] = new
        return cfg
    return f


CASES = [
    {"id": "R01", "what": "dropped conjunct: compat128.api_keygen_keyOk loses its public_key conjunct",
     "edits": [(C128, rep(KEYOK_OLD, KEYOK_NEW))],
     "expect": ["statement of slhdsa.compat128.api_keygen_keyOk changed"]},
    {"id": "R02", "what": "false hypothesis: compat128.verify_internal_correct gains (0 : Nat) = 1",
     "edits": [(C128, rep(VI_OLD, VI_NEW))],
     "expect_build_failure": "SpecWitness"},
    {"id": "R03", "what": "R02 plus deleting the witness that stopped typechecking",
     "edits": [(C128, rep(VI_OLD, VI_NEW)), (WIT, rep(VI_WIT, ""))],
     "expect": ["statement of slhdsa.compat128.verify_internal_correct changed",
                "theorem slhdsa.compat128.verify_internal_correct has hypotheses without a satisfiability witness"],
     "ratchet": True},
    {"id": "R04", "what": "changed spec definition: Spec128.skPk drops n + n bytes instead of 2 * n (same value, other term; proofs unchanged)",
     "edits": [(OLD128, rep("def skPk (sk : Bytes) : Bytes := sk.drop (2 * n)", "def skPk (sk : Bytes) : Bytes := sk.drop (n + n)"))],
     "expect": ["meaning of slhdsa.compat128.api_public_key_correct changed", "Spec128.skPk"]},
    {"id": "R05", "what": "custom axiom proving a root (preflight bypassed)",
     "edits": [(C128, rep("theorem verify_correct :", "axiom mutCheat : False\ntheorem verify_correct :")),
               (C128, rep(V_PROOF, "  exact mutCheat.elim\n"))],
     "expect": ["axioms of slhdsa.compat128.verify_correct changed", "mutCheat"],
     "expect_preflight": "reject"},
    {"id": "R06", "what": "removed root theorem (and its witness)",
     "edits": [(C128, cut("theorem sign_correct :", "#print axioms slhdsa.compat128.sign_correct\n")),
               (WIT, cut("theorem Witness.slhdsa.compat128.sign_correct :", "default, room0 _⟩\n"))],
     "expect": ["theorem slhdsa.compat128.sign_correct was removed"]},
    {"id": "R07", "what": "added vacuous root theorem (hypothesis n < 0) with no witness",
     "edits": [(C128, rep("end slhdsa.compat128", "theorem mut_vacuous (n : Nat) (h : n < 0) : n = 1 :=\n  absurd h (Nat.not_lt_zero n)\n\nend slhdsa.compat128"))],
     "expect": ["theorem slhdsa.compat128.mut_vacuous is new",
                "theorem slhdsa.compat128.mut_vacuous has hypotheses without a satisfiability witness"]},
    {"id": "R08", "what": "config: the reviewed shape_allow entry of Ct.Sign.api_sign removed, so its success hypothesis is unreviewed",
     "edits": [], "config": drop_allow("Ct.Sign.api_sign"),
     "expect": ["theorem Ct.Sign.api_sign assumes success"]},
    {"id": "R09", "what": "config: Ct.Sign.api_sign discharged by a theorem that does not exist",
     "edits": [], "config": rename_discharge("Ct.Sign.api_sign", "Totality.sha2_128s.sign_run", "Totality.sha2_128s.sign_run_missing"),
     "expect": ["shape_allow: Ct.Sign.api_sign is discharged_by Totality.sha2_128s.sign_run_missing, which does not exist"]},
    {"id": "R10", "what": "config: one of the six theorems discharging Ct.Sign.api_sign dropped from its review",
     "edits": [], "config": drop_discharge("Ct.Sign.api_sign", "Totality.sha2_256f.sign_run"),
     "expect": ["shape_allow: Ct.Sign.api_sign is no longer discharged_by Totality.sha2_256f.sign_run, which the golden records"]},
    {"id": "C01", "what": "control: proof-only change (same statement and meaning) is a note, not drift",
     "edits": [(C128, rep(V_PROOF, "  have h := slhdsa.sha2_128s.verify_correct\n  rw [← Spec128.slhVerify_eq]; exact h\n"))],
     "expect_accept": True,
     "expect": ["proof of slhdsa.compat128.verify_correct changed"]},
]


CTOP = "lean-hw/Slhdsa/Proofs/Compress512Top.lean"
GUARD512 = "lean-hw/Slhdsa/Proofs/Hw512/Guard.lean"
CHAIN = "lean-hw/Slhdsa/Proofs/ChainTop.lean"
WHW = "trust/witnesses/SpecWitnessHw.lean"
G_OLD = "    (P : Array U64 8#usize → Prop) : ¬ sha512.hw.compress_block state block"
G_NEW = "    (P : Array U64 8#usize → Prop) (_ht : Arm.haveSha512 = true) : ¬ sha512.hw.compress_block state block"


def with_premises(names):
    def f(cfg):
        cfg = dict(cfg)
        cfg["opaque_premises"] = names
        return cfg
    return f


CASES_HW = [
    {"id": "H01", "what": "axiom bound: the proof of hw-constructive sha256_hw_active_eq picks up Classical.choice",
     "edits": [(CTOP, rep("theorem sha256_hw_active_eq : sha256.hw_active = ok Arm.haveSha2 := rfl",
                          "theorem sha256_hw_active_eq : sha256.hw_active = ok Arm.haveSha2 := by\n  have _ := Classical.em True\n  rfl"))],
     "expect": ["root slhdsa.sha256_hw_active_eq depends on axiom Classical.choice, outside its bound",
                "axioms of slhdsa.sha256_hw_active_eq changed"]},
    {"id": "H02", "what": "config: opaque_premises names a definition (sha256.hw_active), not an opaque constant",
     "edits": [], "config": with_premises(["Arm.haveSha2", "Arm.haveSha512", "slhdsa.sha256.hw_active"]),
     "expect": ["opaque_premises names slhdsa.sha256.hw_active, which is not an opaque constant"]},
    {"id": "H03", "what": "contradictory flag hypotheses: compress_block512_no_spec (Arm.haveSha512 = false) also assumes Arm.haveSha512 = true",
     "edits": [(GUARD512, rep(G_OLD, G_NEW))],
     "expect_build_failure": "SpecWitnessHw"},
    {"id": "H03b", "what": "H03 plus deleting the witness that stopped typechecking",
     "edits": [(GUARD512, rep(G_OLD, G_NEW)),
               (WHW, cut("theorem Witness.slhdsa.compress_block512_no_spec :", "⟨false, rfl⟩\n"))],
     "expect": ["statement of slhdsa.compress_block512_no_spec changed",
                "theorem slhdsa.compress_block512_no_spec has hypotheses without a satisfiability witness"]},
    {"id": "H04", "what": "added vacuous theorem (hypothesis n < 0) in claim module Slhdsa.Proofs.ChainTop, not in the headline list",
     "edits": [(CHAIN, rep("\nend slhdsa", "\ntheorem mut_vacuous_hw (n : Nat) (h : n < 0) : n = 1 :=\n  absurd h (Nat.not_lt_zero n)\n\nend slhdsa"))],
     "expect": ["theorem slhdsa.mut_vacuous_hw is new",
                "theorem slhdsa.mut_vacuous_hw has hypotheses without a satisfiability witness"]},
    {"id": "H05", "what": "config: Arm.haveSha2 dropped from opaque_premises, so witnesses over it no longer count",
     "edits": [], "config": with_premises(["Arm.haveSha512"]),
     "expect": ["satisfiability evidence of slhdsa.hw_compress_block_spec changed",
                "satisfiability evidence of slhdsa.chain_all_undef changed"]},
    {"id": "C02", "what": "control: proof-only change of sha512_hw_active_eq (Eq.refl _ for rfl) is a note, not drift",
     "edits": [(CTOP, rep("theorem sha512_hw_active_eq : sha512.hw_active = ok Arm.haveSha512 := rfl",
                          "theorem sha512_hw_active_eq : sha512.hw_active = ok Arm.haveSha512 := Eq.refl _"))],
     "expect_accept": True,
     "expect": ["proof of slhdsa.sha512_hw_active_eq changed"]},
]
if PROJECT == "lean-hw":
    CASES = CASES_HW


def lib_names(lakefile):
    return re.findall(r'^name = "([^"]+)"', open(lakefile).read(), re.M)[1:]


def sh(cmd, cwd, timeout=7200):
    t = time.time()
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
    return p.returncode, round(time.time() - t, 1), p.stdout + p.stderr


def last_lines(s, n=40):
    return "\n".join(s.strip().splitlines()[-n:])


def make_copy(dst):
    if PROJECT == "lean-hw":
        hw = os.path.join(ROOT, "lean-hw")
        os.makedirs(os.path.join(dst, "lean", ".lake"))
        os.makedirs(os.path.join(dst, "lean-hw", ".lake"))
        subprocess.run(f"cd {LEAN} && tar --exclude=./.lake -cf - . | tar -xf - -C {dst}/lean && "
                       f"ln -s {LEAN}/.lake/packages {dst}/lean/.lake/packages && "
                       f"cd {hw} && tar --exclude=./.lake -cf - . | tar -xf - -C {dst}/lean-hw && "
                       f"cp -a {hw}/.lake/build {dst}/lean-hw/.lake/build && "
                       f"ln -s {ROOT}/.tools {dst}/.tools && mkdir -p {dst}/trust && "
                       f"cp -a {TRUST}/Trust {TRUST}/witnesses {dst}/trust/", shell=True, check=True)
        return
    os.makedirs(os.path.join(dst, "lean", ".lake"))
    subprocess.run(f"cd {LEAN} && tar --exclude=./.lake -cf - . | tar -xf - -C {dst}/lean && "
                   f"cp -a {LEAN}/.lake/build {dst}/lean/.lake/build && "
                   f"ln -s {LEAN}/.lake/packages {dst}/lean/.lake/packages && "
                   f"ln -s {ROOT}/.tools {dst}/.tools && mkdir -p {dst}/trust && "
                   f"cp -a {TRUST}/Trust {TRUST}/witnesses {dst}/trust/", shell=True, check=True)


def main(out):
    shutil.rmtree(SCRATCH, ignore_errors=True)
    # every module the spec-surface config imports (the witnesses among them); Avx2 and Shani are
    # libraries without a root file, so whole-library targets do not build here
    libs = json.load(open(CONFIG))["imports"]
    base = os.path.join(SCRATCH, "base")
    make_copy(base)
    rc, secs, log = sh(["lake", "build"] + libs, os.path.join(base, PROJECT))
    if rc != 0:
        sys.exit("base copy does not build:\n" + last_lines(log))
    rebuilt = len(re.findall(r"Built ", log))
    print(f"base copy builds ({secs}s, {rebuilt} modules rebuilt)", flush=True)
    only = set(os.environ.get("MUT_ONLY", "").split(",")) - {""}
    results = []
    for case in CASES:
        if only and case["id"] not in only:
            continue
        work = os.path.join(SCRATCH, case["id"])
        shutil.rmtree(work, ignore_errors=True)
        make_copy(work)
        lean = os.path.join(work, PROJECT)
        r = {"id": case["id"], "what": case["what"]}
        config = CONFIG
        if case.get("config"):
            config = os.path.join(work, "config.json")
            new_cfg = case["config"](json.load(open(CONFIG)))
            json.dump(new_cfg, open(config, "w"), indent=1)
            r["config_change"] = {k: new_cfg[k] for k in new_cfg if new_cfg[k] != json.load(open(CONFIG)).get(k)}
        try:
            for rel, fn in case["edits"]:
                path = os.path.join(work, rel)
                old = open(path).read()
                new = fn(old)
                assert new != old, f"edit did not apply to {rel}"
                open(path, "w").write(new)
            r["diff"] = "".join(subprocess.run(["diff", "-u", os.path.join(base, rel), os.path.join(work, rel)],
                                               capture_output=True, text=True).stdout
                                for rel in sorted({e[0] for e in case["edits"]}))[-4000:]
        except (ValueError, AssertionError) as e:
            r.update(status="edit-error", detail=str(e), passed=False)
            results.append(r)
            print(f"{r['id']} FAIL edit-error {e}", flush=True)
            continue
        rc, secs, log = sh(["lake", "build"] + libs, lean)
        r["build"] = {"rc": rc, "seconds": secs}
        if rc != 0:
            errs = [l for l in log.splitlines() if "error" in l]
            r["build"]["errors"] = errs[:12]
            want = case.get("expect_build_failure")
            r["passed"] = bool(want) and any(want in l for l in errs)
            r["status"] = "rejected-at-build" if r["passed"] else "build-broke"
            print(f"{r['id']} {'PASS' if r['passed'] else 'FAIL'} build={rc} (rejected at build: {want}) {case['what']}", flush=True)
            if not r["passed"]:
                print(last_lines(log, 30), flush=True)
            results.append(r)
            shutil.rmtree(work)
            continue
        if case.get("expect_build_failure"):
            r.update(passed=False, status="built")
            print(f"{r['id']} FAIL built although a build failure was expected", flush=True)
            results.append(r)
            shutil.rmtree(work)
            continue
        prc, _, plog = sh([sys.executable, os.path.join(TRUST, "preflight.py"), POLICY, "--repo", lean], lean)
        r["preflight"] = {"rc": prc, "report": last_lines(plog, 8)}
        src, ssecs, slog = sh([sys.executable, os.path.join(TRUST, "speclock.py"), "check", config, GOLDEN,
                               "--repo", lean], lean)
        r["speclock"] = {"rc": src, "seconds": ssecs,
                         "report": "\n".join(l for l in slog.splitlines() if "slow root" not in l)[-6000:]}
        named = all(e in slog for e in case.get("expect", []))
        r["named"] = named
        if case.get("expect_accept"):
            r["passed"] = src == 0 and named
        else:
            r["passed"] = src == 1 and named
        if case.get("expect_preflight") == "reject":
            r["passed"] = r["passed"] and prc == 1
        elif prc != 0:
            r["passed"] = False
        if case.get("ratchet"):
            # someone regenerating the golden file to make the drift go away: refused, and nothing
            # written, unless they record the theorem as vacuity debt in the golden file itself
            g1 = os.path.join(work, "golden-update.json")
            urc, _, ulog = sh([sys.executable, os.path.join(TRUST, "speclock.py"), "update", CONFIG, g1,
                               "--repo", lean], lean)
            g2 = os.path.join(work, "golden-debt.json")
            arc, _, alog = sh([sys.executable, os.path.join(TRUST, "speclock.py"), "update", CONFIG, g2,
                               "--repo", lean, "--accept-vacuity-debt"], lean)
            debt = []
            if os.path.exists(g2):
                debt = sorted(k for k, v in json.load(open(g2))["roots"].items() if v["vacuity"]["status"] == "missing")
            r["ratchet"] = {"update_rc": urc, "update_wrote": os.path.exists(g1), "update_log": last_lines(ulog, 4),
                            "accept_rc": arc, "accept_debt": debt}
            ok = urc == 1 and not os.path.exists(g1) and arc == 0 and debt == ["slhdsa.compat128.verify_internal_correct"]
            r["passed"] = r["passed"] and ok
        r["status"] = "ok" if r["passed"] else "unexpected"
        results.append(r)
        shutil.rmtree(work)
        print(f"{r['id']} {'PASS' if r['passed'] else 'FAIL'} build={rc} preflight={prc} speclock={src} {case['what']}", flush=True)
        if not r["passed"]:
            print(r["speclock"]["report"][-3000:], flush=True)
    if only and os.path.exists(out):
        prev = json.load(open(out)).get("results", [])
        ids = {x["id"] for x in results}
        order = [c["id"] for c in CASES]
        results = sorted([x for x in prev if x["id"] not in ids] + results,
                         key=lambda x: order.index(x["id"]) if x["id"] in order else 99)
    summary = {"cases": len(results), "pass": sum(bool(x.get("passed")) for x in results)}
    json.dump({"schema": "mutations-semantic/1", "project": "rust-pq " + PROJECT, "summary": summary,
               "results": results}, open(out, "w"), indent=1)
    print(json.dumps(summary))
    return 0 if summary["pass"] == summary["cases"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
