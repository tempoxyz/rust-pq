#!/usr/bin/env python3
"""Bind the theorems about all 12 pure `verify` functions (6 SHA-2, 6 SHAKE) and
HashSLH-DSA prehash verification (`hash_slh_verify`, `hash_slh_verify_prehashed`)
to the Rust compiled for a target, and record what the theorems rest on
(verify/proof/<target>.txt).

For a target this script
  1. translates the 12 `sets::*::verify` functions afresh from rust/, for that
     target and its feature, and has Lean check the stored theorems against the fresh
     translations (x86-64) or compares the fresh translation with the stored one the
     theorems are about (AArch64), alongside the HashSLH-DSA prehash verify theorems;
  2. walks the fresh/replayed functions (scripts/verify-audit.lean) and lists every
     translated file, hand-written model, opaque constant and specification file they reach;
  3. compares, declaration by declaration, each definition taken from the whole-crate
     translation lean-hw/Slhdsa with a fresh translation for this target;
  4. with --bound FILE, requires every other translated file (including Prehashdigest
     and x86-64 kernels) to be one that FILE says was compared with a fresh translation
     for this target (scripts/check-verify.sh collects FILE from the checks it runs);
  5. compares the list with verify/proof/<target>.txt, or rewrites it with --write.
"""
import argparse
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

core = runpy.run_path(str(Path(__file__).with_name("check-x86-core-proof.py")))
shake_api = runpy.run_path(str(Path(__file__).with_name("check-shake-platform-api.py")))
common = core["common"]
ROOT, LEAN, run, body = common["ROOT"], common["LEAN"], common["run"], common["body"]
SHA2_SETS = common["SETS"]
SHAKE_SETS = shake_api["SETS"]
ALL_SETS = SHA2_SETS + SHAKE_SETS
RECORDS = ROOT / "verify/proof"
AXIOMS = "[propext, Classical.choice, Quot.sound]"
SPAN = re.compile(r"lines \d+:\d+-\d+:\d+")
DECLARATION = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?"
                         r"(?:def|abbrev|structure|inductive|class|instance|axiom)\s+(\S+)", re.MULTILINE)

# Feature of `slhdsa` that verify/Cargo.toml selects for the target, and what the
# whole-crate translation lean-hw/Slhdsa is to the target: the translation its
# theorems are about ("own"), or one made for another build from which only
# target-independent definitions may be taken ("shared").
TARGETS = {
    "x86_64-unknown-linux-gnu": ("platform-sha2", "shared"),
    "aarch64-unknown-linux-gnu": ("hw-sha2", "own"),
}
# What the x86-64 proofs put in place of the whole-crate definitions of the same
# name (lean-hw/X86platform/{Hypertree,Fors}.lean and lean-hw/Shakebatch/X86NativeVerify.lean).
X86_SUBSTITUTED = (
    "sha256::compress", "sha512::compress",
    "sha256::sha256_from", "sha512::sha512_from",
    "sha256::x86::avx512_available",
    "hash::chain_blocks", "wots::wots_pk_from_sig",
    "sha512::parents::path_parents",
    "shake::fors::fors_pk_from_sig", "shake::wots::wots_pk_from_sig",
    "shake::batch", "shake::fors_batch",
    "shake256::stream_x86", "shake256::parallel",
)
ARM_WRAPPERS = ("slhdsa::sha256::hw::arm", "slhdsa::sha512::hw::arm")
PREHASH_THEOREMS = (
    "slhdsa.prehash.digest.hash_slh_verify_spec",
    "slhdsa.prehash.digest.hash_slh_verify_prehashed_spec",
)
SET_META = {
    "sha2_128s": (16, 32, "Sha2", "sha2_128s"),
    "sha2_128f": (16, 32, "Sha2", "sha2_128f"),
    "sha2_192s": (24, 48, "Sha2", "sha2_192s"),
    "sha2_192f": (24, 48, "Sha2", "sha2_192f"),
    "sha2_256s": (32, 64, "Sha2", "sha2_256s"),
    "sha2_256f": (32, 64, "Sha2", "sha2_256f"),
    "shake_128s": (16, 32, "Shake", "sha2_128s"),
    "shake_128f": (16, 32, "Shake", "sha2_128f"),
    "shake_192s": (24, 48, "Shake", "sha2_192s"),
    "shake_192f": (24, 48, "Shake", "sha2_192f"),
    "shake_256s": (32, 64, "Shake", "sha2_256s"),
    "shake_256f": (32, 64, "Shake", "sha2_256f"),
}


def translate(scratch, target, feature, roots, opaque, includes=()):
    out, llbc = scratch / "Slhdsa", scratch / "slhdsa.llbc"
    run([ROOT / ".tools/aeneas/charon/bin/charon", "cargo", "--preset=aeneas",
         *(arg for root in roots for arg in ("--start-from", root)),
         *(arg for name in opaque for arg in ("--opaque", name)),
         *(arg for name in includes for arg in ("--include", name)),
         "--dest-file", llbc, "--", "--locked", "--features", feature, "--target", target],
        ROOT / "rust", stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    run([ROOT / ".tools/aeneas/bin/aeneas", "-backend", "lean", "-abort-on-error", "-no-progress-bar",
         "-split-files", "-dest", out, llbc], ROOT, stdout=subprocess.DEVNULL)
    return out


def table(path):
    """Lean name -> (Rust path, text) for each declaration of an Aeneas file, line numbers removed."""
    out = {}
    for chunk in re.split(r"\n(?=/-- \[)", SPAN.sub("lines <span>", body(path))):
        source = re.match(r"/-- \[([^\]]+)\]", chunk)
        name = DECLARATION.search(chunk.partition("-/")[2])
        if source and name:
            out[name.group(1)] = (source.group(1), chunk.strip())
    return out


def tables(directory):
    return {**table(directory / "Types.lean"), **table(directory / "Funs.lean")}


def root_of(rust_path):
    """A `--start-from` pattern that reaches the item; methods are reached through their module."""
    path = "crate::" + rust_path.removeprefix("slhdsa::")
    return path.partition("::{")[0]


def same_text(target, names, fresh, stored):
    for name in names:
        short = name.removeprefix("slhdsa.")
        while short not in stored and "." in short:
            # What Lean generates for a declaration (`T.casesOn`) stands or falls with it.
            short = short.rpartition(".")[0]
        if short not in stored:
            raise ValueError(f"{name} is not a declaration of lean-hw/Slhdsa")
        if fresh.get(short, (None, None))[1] != stored[short][1]:
            raise ValueError(f"{name}: lean-hw/Slhdsa is not its translation for {target}")


def lean(source, scratch, filename="Binding.lean"):
    file = scratch / filename
    file.write_text(source)
    result = subprocess.run(["lake", "env", "lean", file], cwd=LEAN, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout


AXIOMS_RE = r"\[propext,\s*Classical\.choice,\s*Quot\.sound\]"


def check_axioms(out, theorems):
    for t in theorems:
        if not re.search(rf"'{re.escape(t)}' depends on axioms:\s*{AXIOMS_RE}", out):
            raise ValueError(f"unexpected axioms for {t}\n{out}")
        print(f"'{t}' depends on axioms: {AXIOMS}")
    return re.sub(r"'[^']+' depends on axioms:\s*\[[^\]]*\]\n?", "", out)


def parse_audit(text):
    lines = text.splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith("fresh "))
    pre = lines[:start]
    stmt_start = next(
        (i for i, line in enumerate(pre)
         if re.match(r"\S*(?:verify_(?:fips|spec)|hash_slh_verify(?:_prehashed)?_(?:fips|spec)) : ", line)),
        len(pre),
    )
    statement = pre[stmt_start:]
    facts = [tuple(line.split()) for line in lines[start + 1:] if line.strip()]
    return statement, facts


def x86_shake(target, feature, scratch):
    roots = [f"crate::sets::{s}::verify" for s in SHAKE_SETS]
    fresh = translate(scratch, target, feature, roots, shake_api["CUTS"])
    types = set(common["declarations"](body(LEAN / "Slhdsa/Types.lean")))
    fresh_types = set(common["declarations"](body(fresh / "Types.lean")))
    if fresh_types - types:
        raise ValueError(f"unmatched SHAKE data types: {fresh_types - types}")
    ext_types = (fresh / "TypesExternal_Template.lean").read_text()
    if list(common["declarations"](ext_types[ext_types.index("/-- "):])) != ["axiom shake256.Sponge : Type"]:
        raise ValueError("unexpected SHAKE public sponge state type")
    models = {
        "shake256.Sponge.new": "KxouterRust.shake256.Sponge.new",
        "shake256.Sponge.absorb": "KxouterRust.shake256.Sponge.absorb",
        "shake256.Sponge.finish": "KxouterRust.shake256.Sponge.finish",
        "shake.batch.available": "slhdsa.ShakeBatch.X86.available",
        "shake.fors_batch.recover": "slhdsa.NativeVerify.Fors.recover Kxdispatch.machine X86NativeVerify.slhdsa.ShakeBatch.scalarStream slhdsa.ShakeBatch.X86Native.forsKernel",
        "shake.batch.recover": "slhdsa.NativeVerify.Wots.recover Kxdispatch.machine slhdsa.ShakeBatch.X86Native.wotsKernel X86NativeVerify.slhdsa.ShakeBatch.scalarStream",
    }
    provided = (fresh / "FunsExternal_Template.lean").read_text().split("open slhdsa", 1)[1]
    aliases = []
    seen = set()
    for decl in common["declarations"](provided):
        match = re.fullmatch(r"axiom ([^\s]+)\s*(.*)", decl, re.DOTALL)
        if not match or match[1] not in models:
            raise ValueError(f"unexpected SHAKE verify binding: {decl}")
        name, signature = match.groups()
        seen.add(name)
        binders = signature.rpartition(":")[0]
        args = [a for g in re.findall(r"[{(]([^:{}()]+):", binders) for a in g.split()]
        aliases.append(f"abbrev {name} {signature} := @{models[name]} {' '.join(args)}")
    if seen != set(models):
        raise ValueError(f"missing SHAKE verify bindings: {sorted(set(models) - seen)}")
    ns = "X86ShakeVerify"
    code = [
        "import Lean", "import Shakebatch.X86SegmentedVerify",
        "open Aeneas Aeneas.Std Result ControlFlow Error",
        "set_option maxRecDepth 65536", "set_option maxHeartbeats 0",
        "noncomputable section", "open slhdsa", f"namespace {ns}",
        "abbrev shake256.Sponge := KxouterRust.shake256.Sponge",
        *aliases, body(fresh / "Funs.lean"), f"end {ns}",
    ]
    for s in SHAKE_SETS:
        old = f"SegmentedPublic.slhdsa.sets.{s}.verify"
        claim = f"SegmentedPublic.slhdsa.{s}.verify_spec"
        actual = f"{ns}.sets.{s}.verify"
        code.extend([
            "open Lean Elab Command in", "run_cmd liftCoreM do",
            f"  let old := if (← getEnv).contains `NativeShakeX86Verify.{old} then `NativeShakeX86Verify.{old} else `{old}",
            f"  PlatformProof.bindEntry `NativeShakeX86Verify.{claim} old `{actual} `{actual}_fips",
            f"#print axioms {actual}_fips",
        ])
    names = lambda suffix: ", ".join(f"`{ns}.sets.{s}.verify{suffix}" for s in SHAKE_SETS)
    code.extend([
        core["AUDIT"].read_text(), "set_option pp.fieldNotation false",
        *(f"#check @{ns}.sets.{s}.verify_fips" for s in SHAKE_SETS),
        f"run_cmd Lean.Elab.Command.liftCoreM <| VerifyAudit.report #[{names('')}] #[{names('_fips')}]",
    ])
    out = lean("\n".join(code), scratch, "ShakeVerifyBinding.lean")
    kept = check_axioms(out, [f"{ns}.sets.{s}.verify_fips" for s in SHAKE_SETS])
    return kept, tables(fresh)


def x86_prehash(target, feature, scratch):
    sha2_bindings = {k: v for k, v in core["VERIFY_BINDINGS"].items() if k != "slh.message.digest"}
    opaque = ["crate::" + name.replace(".", "::") for name in sha2_bindings]
    internal_dir, sets_dir = scratch / "internal", scratch / "sets"
    internal_dir.mkdir()
    sets_dir.mkdir()
    fresh = translate(internal_dir, target, feature, ["crate::slh::slh_verify_internal"], opaque)
    types = set(common["declarations"](body(LEAN / "Slhdsa/Types.lean")))
    fresh_types = set(common["declarations"](body(fresh / "Types.lean")))
    if fresh_types - types:
        raise ValueError(f"unmatched prehash SHA-2 internal types: {fresh_types - types}")
    aliases = []
    for path in fresh.glob("*External_Template.lean"):
        txt = path.read_text()
        if "/-- " not in txt:
            continue
        for decl in common["declarations"](txt[txt.index("/-- "):]):
            match = re.fullmatch(r"axiom\s+([^\s:]+)\s*(.*)", decl, re.DOTALL)
            if not match or match[1] not in sha2_bindings:
                raise ValueError(f"unexpected prehash SHA-2 binding in {path}: {decl}")
            name, signature = match.groups()
            args = " N" if signature.startswith(("{N :", "(N :")) else ""
            aliases.append(f"abbrev {name} {signature} := @{sha2_bindings[name]}{args}")
    ns = "X86PrehashSha2Internal"
    bound_ns = "X86PrehashBound"
    sets_ns = "X86PrehashSets"
    verify_ns = "X86PrehashVerify"
    orig_entries = [
        "X86Prehash.PrehashDigestRust.prehash.generic.hash_slh_verify",
        "X86Prehash.PrehashDigestRust.prehash.generic.hash_slh_verify_prehashed",
    ]
    bound_entries = [f"{bound_ns}.{e}" for e in orig_entries]
    orig_theorems = [f"X86Prehash.{t}" for t in PREHASH_THEOREMS]
    bound_theorems = [
        f"{verify_ns}.hash_slh_verify_fips",
        f"{verify_ns}.hash_slh_verify_prehashed_fips",
    ]
    set_roots = [f"crate::prehash::{s}::{fn}" for s in ALL_SETS for fn in ("hash_slh_verify", "hash_slh_verify_prehashed")]
    set_opaque = ["crate::prehash::generic::hash_slh_verify", "crate::prehash::generic::hash_slh_verify_prehashed"]
    sets_fresh = translate(sets_dir, target, feature, set_roots, set_opaque)
    prehash_types = set(common["declarations"](body(LEAN / "Prehashdigest/Types.lean", "PrehashDigestRust")))
    sets_types = set(common["declarations"](body(sets_fresh / "Types.lean")))
    if sets_types - prehash_types:
        raise ValueError(f"unmatched prehash set wrapper types: {sets_types - prehash_types}")
    set_bindings = {
        "prehash.generic.hash_slh_verify": bound_entries[0],
        "prehash.generic.hash_slh_verify_prehashed": bound_entries[1],
    }
    set_aliases = []
    for path in sets_fresh.glob("*External_Template.lean"):
        txt = path.read_text()
        if "/-- " not in txt:
            continue
        for decl in common["declarations"](txt[txt.index("/-- "):]):
            match = re.fullmatch(r"axiom\s+([^\s:]+)\s*(.*)", decl, re.DOTALL)
            if not match or match[1] not in set_bindings:
                raise ValueError(f"unexpected prehash set binding in {path}: {decl}")
            name, signature = match.groups()
            binders = signature.rpartition(":")[0]
            args = [a for g in re.findall(r"[{(]([^:{}()]+):", binders) for a in g.split()]
            set_aliases.append(f"abbrev {name} {signature} := @{set_bindings[name]} {' '.join(args)}")
    bt = chr(96)
    names = lambda items: ", ".join(bt + item for item in items)
    code = [
        "import Lean", "import Prehash.X86Digest", "import X86platform.Public",
        "open Aeneas Aeneas.Std Result ControlFlow Error",
        "set_option maxRecDepth 65536", "set_option maxHeartbeats 0",
        "noncomputable section",
        "section", "open slhdsa", f"namespace {ns}",
        *aliases, body(fresh / "Funs.lean"), f"end {ns}", "end",
        "run_cmd Lean.Elab.Command.liftCoreM <| PlatformProof.replay "
        f"{bt}{bound_ns} [({bt}X86Prehash.slhdsa.slh.slh_verify_internal, {bt}{ns}.slh.slh_verify_internal)] "
        f"#[{names(orig_entries)}] (extraModules := [{bt}Prehash, {bt}Prehashdigest])",
    ]
    for orig_thm, orig_ent, bound_ent, bound_thm in zip(orig_theorems, orig_entries, bound_entries, bound_theorems):
        code.append(
            f"run_cmd Lean.Elab.Command.liftCoreM <| PlatformProof.bindEntry "
            f"{bt}{orig_thm} {bt}{orig_ent} {bt}{bound_ent} {bt}{bound_thm}"
        )
        code.append(f"#print axioms {bound_thm}")
    code.extend([
        "section", "open PrehashDigestRust", f"namespace {sets_ns}",
        *set_aliases, body(sets_fresh / "Funs.lean"), f"end {sets_ns}",
    ])
    set_entries = []
    set_theorems = []
    for s in ALL_SETS:
        n, pk_bytes, fam, sha2_spec = SET_META[s]
        params_ref = f"{sets_ns}.sets.{s}.params.PARAMS"
        fam_ref = f"PrehashDigestRust.family.HashFamily.{fam}"
        hf_proof = (
            f"simp [slhdsa.prehash.digest.familyParams, hP]"
            if fam == "Sha2"
            else f"simp [slhdsa.prehash.digest.familyParams, slhdsa.Shake.params, hP, Spec.{s}]"
        )
        v_ent = f"{sets_ns}.prehash.{s}.hash_slh_verify"
        vp_ent = f"{sets_ns}.prehash.{s}.hash_slh_verify_prehashed"
        v_thm = f"{verify_ns}.sets.{s}.hash_slh_verify_fips"
        vp_thm = f"{verify_ns}.sets.{s}.hash_slh_verify_prehashed_fips"
        set_entries.extend([v_ent, vp_ent])
        set_theorems.extend([v_thm, vp_thm])
        code.extend([
            f"theorem {v_thm} (m sig ctx : Slice Std.U8) (ph : PrehashDigestRust.prehash.PreHash) "
            f"(pk : Std.Array Std.U8 {pk_bytes}#usize) (hm : slhdsa.prehash.digest.HashRoom ph m.length) :",
            f"    {v_ent} m sig ctx ph pk ⦃ b =>",
            f"      b = Spec.PreHash.hashSlhVerify Spec.{s} (slhdsa.bytes m.val) (slhdsa.bytes sig.val) "
            f"(slhdsa.bytes ctx.val) (slhdsa.prehash.digest.preHashS ph) (slhdsa.bytes pk.val) ⦄ := by",
            f"  have hP : slhdsa.paramsS (PrehashDigestRust.toSlhParams {params_ref}) = Spec.{sha2_spec} := by",
            f"    simp [slhdsa.paramsS, PrehashDigestRust.toSlhParams, global_simps, Spec.{sha2_spec}]",
            f"  have hpn : slhdsa.PN (PrehashDigestRust.toSlhParams {params_ref}) {n}#usize :=",
            f"    ⟨by rw [hP]; exact Spec.{sha2_spec}_valid, by simp [PrehashDigestRust.toSlhParams, global_simps]⟩",
            f"  have hF : slhdsa.prehash.digest.familyParams {fam_ref} {params_ref} = Spec.{s} := by",
            f"    {hf_proof}",
            f"  unfold {v_ent}",
            f"  let* ⟨ s, s_post ⟩ ← Array.to_slice.step_spec",
            f"  apply WP.spec_mono ({bound_theorems[0]} {n}#usize {fam_ref} {params_ref} hpn m sig ctx ph s (by simp [s_post]) hm)",
            f"  intro b hb",
            f"  rw [hb, s_post, Array.val_to_slice, hF]",
            f"#print axioms {v_thm}",
            f"theorem {vp_thm} (digest sig ctx : Slice Std.U8) (ph : PrehashDigestRust.prehash.PreHash) "
            f"(pk : Std.Array Std.U8 {pk_bytes}#usize) :",
            f"    {vp_ent} digest sig ctx ph pk ⦃ b =>",
            f"      b = Spec.PreHash.hashSlhVerifyPrehashed Spec.{s} (slhdsa.bytes digest.val) (slhdsa.bytes sig.val) "
            f"(slhdsa.bytes ctx.val) (slhdsa.prehash.digest.preHashS ph) (slhdsa.bytes pk.val) ⦄ := by",
            f"  have hP : slhdsa.paramsS (PrehashDigestRust.toSlhParams {params_ref}) = Spec.{sha2_spec} := by",
            f"    simp [slhdsa.paramsS, PrehashDigestRust.toSlhParams, global_simps, Spec.{sha2_spec}]",
            f"  have hpn : slhdsa.PN (PrehashDigestRust.toSlhParams {params_ref}) {n}#usize :=",
            f"    ⟨by rw [hP]; exact Spec.{sha2_spec}_valid, by simp [PrehashDigestRust.toSlhParams, global_simps]⟩",
            f"  have hF : slhdsa.prehash.digest.familyParams {fam_ref} {params_ref} = Spec.{s} := by",
            f"    {hf_proof}",
            f"  unfold {vp_ent}",
            f"  let* ⟨ s, s_post ⟩ ← Array.to_slice.step_spec",
            f"  apply WP.spec_mono ({bound_theorems[1]} {n}#usize {fam_ref} {params_ref} hpn digest sig ctx ph s (by simp [s_post]))",
            f"  intro b hb",
            f"  rw [hb, s_post, Array.val_to_slice, hF]",
            f"#print axioms {vp_thm}",
        ])
    all_entries = bound_entries + set_entries
    all_theorems = bound_theorems + set_theorems
    code.extend([
        "end",
        "open slhdsa",
        core["AUDIT"].read_text(),
        "set_option pp.fieldNotation false",
        *(f"#check @{t}" for t in all_theorems),
        f"run_cmd Lean.Elab.Command.liftCoreM <| VerifyAudit.report #[{names(all_entries)}] #[{names(all_theorems)}]",
    ])
    out = lean("\n".join(code), scratch, "PrehashVerifyBinding.lean")
    kept = check_axioms(out, all_theorems)
    return kept, tables(fresh), len(all_theorems)


def x86(target, feature, scratch, no_build=False):
    if not no_build:
        run(["lake", "build", "X86platform.Public", "Shakebatch.X86SegmentedVerify", "Prehash.X86Digest"],
            LEAN, stdout=subprocess.DEVNULL)
    sha2_dir, shake_dir, prehash_dir = scratch / "sha2", scratch / "shake", scratch / "prehash"
    for d in (sha2_dir, shake_dir, prehash_dir):
        d.mkdir()
    audit_sha2 = sha2_dir / "audit"
    core["check"](sha2_dir, core["VERIFY_ENTRIES"], core["VERIFY_BINDINGS"], "X86platform.Public", "X86Verify",
                  target, audit_sha2)
    stmt_sha2, facts_sha2 = parse_audit(audit_sha2.read_text())
    audit_shake, fresh_shake = x86_shake(target, feature, shake_dir)
    stmt_shake, facts_shake = parse_audit(audit_shake)
    audit_prehash, fresh_prehash, prehash_count = x86_prehash(target, feature, prehash_dir)
    stmt_prehash, facts_prehash = parse_audit(audit_prehash)
    facts = sorted(set(facts_sha2) | set(facts_shake) | set(facts_prehash))
    fresh = {**tables(sha2_dir / "Slhdsa"), **fresh_shake, **fresh_prehash}
    return (stmt_sha2, stmt_shake, stmt_prehash), facts, fresh, len(ALL_SETS) + prehash_count


def arm(target, feature, scratch, no_build=False):
    if not no_build:
        run(["lake", "build", "Slhdsa.Proofs.Sets", "Shakebatch.Sets"],
            LEAN, stdout=subprocess.DEVNULL)
    roots = [f"crate::sets::{s}::verify" for s in ALL_SETS] + [
        "crate::sha256::sha256", "crate::sha512::sha512", "crate::shake256::shake256",
    ]
    fresh = translate(scratch, target, feature, roots, ARM_WRAPPERS)
    # Every function Aeneas left out is a wrapper with a hand-written definition.
    models = "".join((LEAN / "Slhdsa" / f).read_text() for f in ("TypesExternal.lean", "FunsExternal.lean"))
    for template in fresh.glob("*External_Template.lean"):
        for name in re.findall(r"^axiom ([^\s:]+)", template.read_text(), re.MULTILINE):
            if not re.search(r"^def " + re.escape(name) + r"\b", models, re.MULTILINE):
                raise ValueError(f"no definition for {name} in lean-hw/Slhdsa/{{Types,Funs}}External.lean")
    entries = [f"slhdsa.sets.{s}.verify" for s in ALL_SETS]
    theorems = [f"slhdsa.{s}.verify_spec" for s in ALL_SETS]
    names = lambda items: ", ".join("`" + item for item in items)
    out = lean("\n".join([
        "import Lean", "import Slhdsa.Proofs.Sets", "import Shakebatch.Sets",
        core["AUDIT"].read_text(), "set_option pp.fieldNotation false",
        *(f"#check @slhdsa.{s}.verify_spec" for s in ALL_SETS),
        *(f"#print axioms {theorem}" for theorem in theorems),
        f"run_cmd Lean.Elab.Command.liftCoreM <| VerifyAudit.report #[{names(entries)}] #[{names(theorems)}]",
    ]), scratch)
    kept = check_axioms(out, theorems)
    stmt_all, facts = parse_audit(kept)
    return (stmt_all,), facts, tables(fresh), len(theorems)


def covered(target, others, bound):
    compared = {tuple(line.split()) for line in Path(bound).read_text().splitlines()}
    missing = [f for f in others if (f, target) not in compared and (f.split(".")[0], target) not in compared]
    if missing:
        raise ValueError(f"{target}: no check compared these with a fresh translation: {missing}")
    print(f"{target}: all {len(others)} separately translated files were compared with fresh translations")


def check(target, bound, write, needs=None, no_build=False):
    feature, whole_crate = TARGETS[target]
    stored = tables(LEAN / "Slhdsa")
    with tempfile.TemporaryDirectory() as temp:
        scratch = Path(temp)
        statements, facts, fresh, theorem_count = (x86 if target.startswith("x86_64") else arm)(target, feature, scratch, no_build)
        translated = {}
        for fact in facts:
            if fact[0] == "translated":
                translated.setdefault(fact[1], []).append(fact[2])
        # Definitions of the whole-crate translation, against a translation for this target.
        ours = sorted(translated.get("Slhdsa.Funs", []) + translated.get("Slhdsa.Types", []))
        if whole_crate == "shared" and ours:
            again = scratch / "shared"
            again.mkdir()
            roots = sorted({root_of(stored[n.removeprefix("slhdsa.")][0]) for n in ours
                            if n.removeprefix("slhdsa.") in stored})
            fresh = {**fresh, **tables(translate(again, target, feature, roots,
                                                 ["crate::" + n for n in X86_SUBSTITUTED]))}
        same_text(target, ours, fresh, stored)
        print(f"{target}: {len(ours)} declarations of lean-hw/Slhdsa are their translation for this target")
    # Every other translated file must have been compared by a check that ran for this target.
    files = sorted({fact[1] for fact in facts if fact[0] == "extracted"})
    others = [f for f in files if f.split(".")[0] != "Slhdsa"]
    if needs is not None:
        with open(needs, "a") as out:
            out.writelines(f"{f} {target}\n" for f in others)
    elif bound is None:
        if others:
            print(f"{target}: {len(others)} separately translated files not checked for coverage (no --bound)")
    else:
        covered(target, others, bound)
    is_x86 = target.startswith("x86_64")
    scope_fns = "`verify`, `hash_slh_verify` and `hash_slh_verify_prehashed`" if is_x86 else "`verify`"
    scope_desc = (
        "all 12 FIPS 205 parameter sets plus HashSLH-DSA prehash verify"
        if is_x86 else
        "all 12 FIPS 205 parameter sets"
    )
    record = [
        f"# What the theorems about {scope_fns} rest on: {target}, `slhdsa` with feature `{feature}`.",
        "# Written by scripts/check-verify-binding.py --write. scripts/check-verify.sh fails when the",
        "# list no longer matches the proofs, so a change here is a change to review.",
        "#",
        f"# Bound theorems ({scope_desc}):",
        *(("#   " + line) for stmt in statements for line in stmt),
        f"# Axioms of all {theorem_count} theorems: {AXIOMS[1:-1]}.",
        "#",
        "# extracted      a file Aeneas wrote from the Rust; the check compares it with a fresh translation",
        "# shared         a definition of the whole-crate translation made for another build, used here",
        "#                because its Rust is the same; the check compares it with a translation for this target",
        "# model          a hand-written definition of what a processor instruction or an untranslated",
        "#                function does; the theorem assumes it",
        "# support        a hand-written definition the models or the links between translations use",
        "# opaque         a constant with no definition: whether the processor has a feature",
        "# specification  a file of the FIPS 205 specification the function is proved equal to",
    ]
    for kind in ("extracted", "shared", "model", "support", "opaque", "specification"):
        for fact in facts:
            if fact[0] == kind:
                record.append(" ".join(fact))
            elif kind == "shared" and whole_crate == "shared" and fact[0] == "translated" and fact[2] in set(ours):
                record.append(f"shared {fact[1]} {fact[2]}")
    text = "\n".join(record) + "\n"
    path = RECORDS / f"{target}.txt"
    if write:
        RECORDS.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        print(f"wrote {path.relative_to(ROOT)}")
    elif not path.exists() or path.read_text() != text:
        sys.stdout.write(text)
        raise ValueError(f"{path.relative_to(ROOT)} is out of date: what the theorems rest on has changed "
                         "(the current list is above; --write records it)")
    counts = {kind: sum(fact[0] == kind for fact in facts) for kind in ("extracted", "model", "opaque")}
    summary_scope = "all 12 sets + HashSLH-DSA prehash" if is_x86 else "all 12 sets"
    print(f"{target}: verify is bound to the source for {summary_scope} "
          f"({counts['extracted']} translated files, {counts['model']} hand-written models, "
          f"{counts['opaque']} processor-feature constants; see {path.relative_to(ROOT)})", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--target", action="append", choices=list(TARGETS))
    parser.add_argument("--bound", metavar="FILE", help="lines `<package> <target>`: translations already compared")
    parser.add_argument("--needs", metavar="FILE",
                        help="write the separately translated files to FILE instead of looking for them in --bound")
    parser.add_argument("--covered", metavar="FILE", help="only check that --bound covers what --needs wrote to FILE")
    parser.add_argument("--no-build", action="store_true", help="skip lake build (when modules are already built)")
    parser.add_argument("--write", action="store_true", help="rewrite verify/proof/<target>.txt")
    args = parser.parse_args()
    if args.covered:
        if not args.bound:
            parser.error("--covered needs --bound")
        needed = [line.split() for line in Path(args.covered).read_text().splitlines()]
        for target in TARGETS:
            covered(target, [f for f, wanted in needed if wanted == target], args.bound)
        sys.exit(0)
    if args.needs:
        Path(args.needs).write_text("")
    for target in args.target or TARGETS:
        check(target, args.bound, args.write, args.needs, args.no_build)
