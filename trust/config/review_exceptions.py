#!/usr/bin/env python3
"""Write the reviewed preflight exceptions for rust-pq lean/ into config/lean.preflight.json.

Each entry names the constructs a file may use, why that was accepted after reading it, and the
file's SHA-256 at review time; any edit to the file voids the entry (preflight.py), so the file must
be read again before this script is re-run for it.

Common ground for the tactic and term extensions below: they only change how source text
elaborates. Every resulting statement and definition is kernel-checked, and speclock hashes the
kernel terms of every headline theorem and its whole meaning closure, so an extension that made a
statement or definition read differently from its text would show up as spec-surface drift.
"""
import hashlib, json, os, sys

TACTIC = "tactic macro or elaborator: builds proof terms only, which the kernel checks"
AXCHECK = ("run_cmd only calls Lean.collectAxioms on listed theorems and throws if one depends on an "
           "axiom outside propext/Classical.choice/Quot.sound; reads the environment, adds nothing")

REVIEW = {
    "Facade/PublicSession.lean": (["macro", "run_cmd"], "local tactic macro apply_public_entries (" + TACTIC + "); " + AXCHECK),
    "Facade/EndToEnd.lean": (["run_cmd", "import Lean.Util.CollectAxioms"], AXCHECK + "; the import provides collectAxioms"),
    "Ct/Attr.lean": (["register_simp_attr", "register_label_attr", "import Lean"],
        "declares the ct_erase simp set and the ct_rel label set; registering an attribute adds no "
        "declarations, and every lemma later tagged with them is an ordinary kernel-checked theorem"),
    "Facade/SetNames.lean": (["macro"], "local command macro named_set: emits abbrev/instance aliases of the long set names; the aliases are ordinary kernel-checked definitions"),
    "Facade/Der.lean": (["macro"], "local tactic macro der_errors (simp with a fixed lemma list); " + TACTIC),
    "Ct/Sign.lean": (["macro"], "tactic macro inv (rw/obtain/subst); " + TACTIC),
    "Ct/ShakeSets.lean": (["macro"], "tactic macro suite_traces; " + TACTIC),
    "Ct/ShakeSponge.lean": (["macro"], "tactic macro sponge_steps; " + TACTIC),
    "Ct/ShakePermutation.lean": (["macro"], "tactic macro fixed_lanes; " + TACTIC),
    "Ct/ShakeEncoding.lean": (["macro"], "tactic macro codec_traces; " + TACTIC),
    "Ct/Erase.lean": (["syntax", "macro_rules", "elab"],
        "ct_erase_tac / ct_erase_rec_tac tactics and the #ct_derive_erasure command, which states and proves "
        "erase_eq theorems for the instrumented copies; each is an ordinary theorem checked by the kernel"),
    "Ct/Check.lean": (["elab"],
        "#ct_check, #ct_expect_reject and #ct_resolves commands: read definitions and throw on a "
        "reported constant; add no declarations"),
    "Ct/Tactic.lean": (["elab", "macro"], "ct_facts, ct_side, ct_clean, ct_call, ct_uncurry, ct_step, ct_steps; " + TACTIC),
    "Ct/Heads.lean": (["elab", "macro"], "heads_facts, heads_disch, heads_range and related tactics; " + TACTIC),
    "Ct/Do.lean": (["partial", "@[term_elab]"],
        "do-notation elaborator for Ct.Leak (adapted from Aeneas Do/Elab.lean): the partial defs are "
        "meta-level elaborator helpers that run only at elaboration and are not referenced by any "
        "theorem; the term elaborator's output (the slhdsa_leak definitions) is kernel-checked and "
        "pinned by the meaning-closure hashes"),
    "Spec/AppleSha2NativeSession.lean": (["run_cmd"], AXCHECK),
    "Spec/AppleNativeSession.lean": (["run_cmd", "import Lean.Util.CollectAxioms"], AXCHECK + "; the import provides collectAxioms"),
    "Spec/ApplePureNativeSession.lean": (["run_cmd"], AXCHECK),
    "Spec/AppleSha2PublicSession.lean": (["run_cmd"], AXCHECK),
    "Spec/AppleNativeVerdict.lean": (["run_cmd"], AXCHECK),
    "Facade/NativeAgreement.lean": (["run_cmd"], AXCHECK),
    "Facade/ApplePublicAgreement.lean": (["run_cmd"], AXCHECK),
    "../trust/Trust/SatGoal.lean": (["elab", "import Lean"],
        "speclock_goal% term elaborator: builds the satisfiability goal of a named theorem from its "
        "kernel type (with over%, listed constants become existentials, Trust.generalizeOver); speclock independently rebuilds the goal and has the kernel check each witness against it"),
}

# lean-hw/: the shared files above that its headline closure reaches (symbolic links into ../lean,
# so the same text and digest), and the files of its own that need an exception.
HW_SHARED = ["Ct/Attr.lean", "Ct/Check.lean", "Ct/Do.lean", "Ct/Erase.lean", "Ct/Heads.lean",
             "Ct/ShakeEncoding.lean", "Ct/ShakePermutation.lean", "Ct/ShakeSets.lean", "Ct/ShakeSponge.lean",
             "Ct/Sign.lean", "Ct/Tactic.lean", "Facade/Der.lean", "Facade/EndToEnd.lean",
             "Facade/PublicSession.lean", "Facade/SetNames.lean", "../trust/Trust/SatGoal.lean"]
HW_REVIEW = {
    "Arm.lean": (["opaque"],
        "haveSha2 and haveSha512 : Bool stand for the run-time CPU feature checks; opaque adds a constant "
        "the kernel cannot unfold and no axiom, so every theorem holds for both values"),
    "Ct/Hw/Chain.lean": (["macro"], "tactic macros ct_step_l, ct_step_e, ct_step_c (refine Rel.bind / ct_step); " + TACTIC),
    "Ct/Hw/Lanes.lean": (["macro"], "tactic macros ct_step_s, ct_steps_s, slots_tac; " + TACTIC),
    "Slhdsa/Proofs/Hw/ChainLane.lean": (["macro"], "tactic macro ntac (simp only with a fixed lemma list); " + TACTIC),
    "Slhdsa/Proofs/Hw/ChainModel.lean": (["macro"], "tactic macro bvtac (BitVec.eq_of_getLsbD_eq and simp only); " + TACTIC),
}


def main():
    policy, lean_dir = sys.argv[1], sys.argv[2]
    project = sys.argv[3] if len(sys.argv) > 3 else "lean"
    pol = json.load(open(policy))
    exc = {}
    review = REVIEW if project == "lean" else {**{k: REVIEW[k] for k in HW_SHARED}, **HW_REVIEW}
    for rel, (allow, reason) in sorted(review.items()):
        with open(os.path.join(lean_dir, rel), "rb") as f:
            exc[rel] = {"allow": allow, "reason": reason, "sha256": hashlib.sha256(f.read()).hexdigest()}
    pol["reviewed_exceptions"] = exc
    with open(policy, "w") as f:
        json.dump(pol, f, indent=1, sort_keys=True)
        f.write("\n")
    print(f"{len(exc)} reviewed exceptions written")

if __name__ == "__main__":
    main()
