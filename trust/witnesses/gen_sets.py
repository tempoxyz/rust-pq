#!/usr/bin/env python3
"""Generate trust/witnesses/SpecWitness/Sets.lean: satisfiability witnesses for the per-set
theorems (the six SHA2 parameter sets share one shape, so one template covers each).
Every witness is checked twice: by Lean when the file builds, and by speclock, which
rebuilds the goal from the theorem's kernel statement and has the kernel check the witness."""
import sys

SETS = ["sha2_128s", "sha2_128f", "sha2_192s", "sha2_192f", "sha2_256s", "sha2_256f"]

T = r'''
/-! ## @SET -/

-- Ct.Theorems.@SET: two inputs of equal length.
theorem Witness.Ct.Theorems.@SET.public_key_from_ct : speclock_goal% Ct.Theorems.@SET.public_key_from_ct :=
  ⟨e0, e0, rfl⟩
theorem Witness.Ct.Theorems.@SET.secret_key_from_ct : speclock_goal% Ct.Theorems.@SET.secret_key_from_ct :=
  ⟨e0, e0, rfl⟩
theorem Witness.Ct.Theorems.@SET.signature_len_ok_ct : speclock_goal% Ct.Theorems.@SET.signature_len_ok_ct :=
  ⟨e0, e0, rfl⟩
theorem Witness.Ct.Theorems.@SET.spki_decode_ct : speclock_goal% Ct.Theorems.@SET.spki_decode_ct :=
  ⟨e0, e0, rfl, rfl⟩
theorem Witness.Ct.Theorems.@SET.spki_decode_trace : speclock_goal% Ct.Theorems.@SET.spki_decode_trace :=
  ⟨e0, e0, rfl, rfl⟩
theorem Witness.Ct.Theorems.@SET.pkcs8_decode_ct : speclock_goal% Ct.Theorems.@SET.pkcs8_decode_ct :=
  ⟨e0, e0, default, default, rfl, rfl⟩
theorem Witness.Ct.Theorems.@SET.pkcs8_decode_trace : speclock_goal% Ct.Theorems.@SET.pkcs8_decode_trace :=
  ⟨e0, e0, default, default, rfl, rfl⟩
-- A context of 256 bytes.
theorem Witness.Ct.Theorems.@SET.sign_long_context : speclock_goal% Ct.Theorems.@SET.sign_long_context :=
  ⟨e0, ctx256, default, default, default, e0, ctx256_long⟩

-- Signing runs that return: the real function returns (its spec), so its instrumented copy does.
theorem Witness.Ct.Theorems.@SET.sign_simulated : speclock_goal% Ct.Theorems.@SET.sign_simulated := by
  obtain ⟨pk, hpk, -⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.@SET.public_key_spec default)
  obtain ⟨r, hr, hb⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.@SET.sign_spec e0 e0 default default (room0 _))
  obtain ⟨sig, rfl⟩ := some_of_map_slhSign hb bytes_e0_len
  obtain ⟨t, ht⟩ := _root_.Ct.Leak.erase_eq_ok.mp
    ((_root_.slhdsa_leak.sets.@SET.sign.erase_eq _ _ _ _).trans hr)
  exact ⟨e0, e0, default, default, pk, hpk, room0 _, sig, t, ht⟩
theorem Witness.Ct.Theorems.@SET.slh_sign_simulated : speclock_goal% Ct.Theorems.@SET.slh_sign_simulated := by
  obtain ⟨pk, hpk, -⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.@SET.public_key_spec default)
  obtain ⟨r, hr, hb⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.@SET.slh_sign_spec e0 e0 default default (room0 _))
  obtain ⟨sig, rfl⟩ := some_of_map_slhSign hb bytes_e0_len
  obtain ⟨t, ht⟩ := _root_.Ct.Leak.erase_eq_ok.mp
    ((_root_.slhdsa_leak.sets.@SET.slh_sign.erase_eq _ _ _ _).trans hr)
  exact ⟨e0, e0, default, default, pk, hpk, room0 _, sig, t, ht⟩
theorem Witness.Ct.Theorems.@SET.sign_deterministic_simulated :
    speclock_goal% Ct.Theorems.@SET.sign_deterministic_simulated := by
  obtain ⟨pk, hpk, -⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.@SET.public_key_spec default)
  obtain ⟨r, hr, hb⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.@SET.sign_deterministic_spec e0 e0 default (room0 _))
  obtain ⟨sig, rfl⟩ := some_of_map_slhSign hb bytes_e0_len
  obtain ⟨t, ht⟩ := _root_.Ct.Leak.erase_eq_ok.mp
    ((_root_.slhdsa_leak.sets.@SET.sign_deterministic.erase_eq _ _ _).trans hr)
  exact ⟨e0, e0, default, pk, hpk, room0 _, sig, t, ht⟩
theorem Witness.Ct.Theorems.@SET.slh_sign_internal_simulated :
    speclock_goal% Ct.Theorems.@SET.slh_sign_internal_simulated := by
  obtain ⟨pk, hpk, -⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.@SET.public_key_spec default)
  obtain ⟨sig, hr, -⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.@SET.slh_sign_internal_spec e0 default default (room0 _))
  obtain ⟨t, ht⟩ := _root_.Ct.Leak.erase_eq_ok.mp
    ((_root_.slhdsa_leak.sets.@SET.slh_sign_internal.erase_eq _ _ _).trans hr)
  exact ⟨e0, default, default, pk, hpk, room0 _, sig, t, ht⟩
-- Two runs: the same key and randomness twice.
theorem Witness.Ct.Theorems.@SET.sign_two_runs : speclock_goal% Ct.Theorems.@SET.sign_two_runs := by
  obtain ⟨pk, hpk, -⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.@SET.public_key_spec default)
  obtain ⟨r, hr, hb⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.@SET.sign_spec e0 e0 default default (room0 _))
  obtain ⟨sig, rfl⟩ := some_of_map_slhSign hb bytes_e0_len
  obtain ⟨t, ht⟩ := _root_.Ct.Leak.erase_eq_ok.mp
    ((_root_.slhdsa_leak.sets.@SET.sign.erase_eq _ _ _ _).trans hr)
  exact ⟨e0, e0, default, default, default, default, pk, hpk, hpk, room0 _, sig, t, t, ht, ht⟩

-- slhdsa.@SET: room for the message (the empty message).
theorem Witness.slhdsa.@SET.sign_correct : speclock_goal% slhdsa.@SET.sign_correct :=
  ⟨e0, e0, default, default, room0 _⟩
theorem Witness.slhdsa.@SET.api_sign_correct : speclock_goal% slhdsa.@SET.api_sign_correct :=
  ⟨e0, e0, default, default, room0 _⟩
theorem Witness.slhdsa.@SET.api_sign_deterministic_correct :
    speclock_goal% slhdsa.@SET.api_sign_deterministic_correct :=
  ⟨e0, e0, default, room0 _⟩
theorem Witness.slhdsa.@SET.sign_internal_correct : speclock_goal% slhdsa.@SET.sign_internal_correct :=
  ⟨e0, default, default, room0 _⟩
theorem Witness.slhdsa.@SET.verify_correct : speclock_goal% slhdsa.@SET.verify_correct :=
  ⟨e0, e0, e0, default, room0 _⟩
theorem Witness.slhdsa.@SET.api_verify_correct : speclock_goal% slhdsa.@SET.api_verify_correct :=
  ⟨e0, e0, e0, default, room0 _⟩
theorem Witness.slhdsa.@SET.verify_internal_correct : speclock_goal% slhdsa.@SET.verify_internal_correct :=
  ⟨e0, e0, default, room0 _⟩

-- Key generation returns (its spec).
theorem Witness.slhdsa.@SET.api_keygen_keyOk : speclock_goal% slhdsa.@SET.api_keygen_keyOk := by
  obtain ⟨r, hr, -⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.@SET.keygen_spec default default default)
  exact ⟨default, default, default, r.1, r.2, hr⟩
theorem Witness.slhdsa.@SET.keygen_keyOk : speclock_goal% slhdsa.@SET.keygen_keyOk := by
  obtain ⟨r, hr, -⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.@SET.slh_keygen_internal_spec default default default)
  exact ⟨default, default, default, r.1, r.2, hr⟩
theorem Witness.slhdsa.@SET.api_complete_sign : speclock_goal% slhdsa.@SET.api_complete_sign := by
  obtain ⟨r, hr, -⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.@SET.keygen_spec default default default)
  exact ⟨default, default, default, r.1, r.2, hr, e0, e0, default, room0 _, ctx0_le⟩
theorem Witness.slhdsa.@SET.api_complete_sign_deterministic :
    speclock_goal% slhdsa.@SET.api_complete_sign_deterministic := by
  obtain ⟨r, hr, -⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.@SET.keygen_spec default default default)
  exact ⟨default, default, default, r.1, r.2, hr, e0, e0, room0 _, ctx0_le⟩
theorem Witness.slhdsa.@SET.complete : speclock_goal% slhdsa.@SET.complete := by
  obtain ⟨r, hr, -⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.@SET.slh_keygen_internal_spec default default default)
  exact ⟨default, default, default, r.1, r.2, hr, e0, e0, default, room0 _, ctx0_le⟩
theorem Witness.slhdsa.@SET.complete_internal : speclock_goal% slhdsa.@SET.complete_internal := by
  obtain ⟨r, hr, -⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.@SET.slh_keygen_internal_spec default default default)
  exact ⟨default, default, default, r.1, r.2, hr, e0, default, room0 _⟩

-- Encoders return (their specs); the same input twice for injectivity.
theorem Witness.slhdsa.@SET.pkcs8_decode_encode : speclock_goal% slhdsa.@SET.pkcs8_decode_encode := by
  obtain ⟨der, h, -⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.@SET.pkcs8_encode_spec default default)
  exact ⟨default, default, default, der, h⟩
theorem Witness.slhdsa.@SET.pkcs8_encode_injective : speclock_goal% slhdsa.@SET.pkcs8_encode_injective := by
  obtain ⟨der, h, -⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.@SET.pkcs8_encode_spec default default)
  exact ⟨default, default, default, default, der, h, h⟩
theorem Witness.slhdsa.@SET.spki_decode_encode : speclock_goal% slhdsa.@SET.spki_decode_encode := by
  obtain ⟨der, h, -⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.@SET.spki_encode_spec default)
  exact ⟨default, der, h⟩
theorem Witness.slhdsa.@SET.spki_encode_injective : speclock_goal% slhdsa.@SET.spki_encode_injective := by
  obtain ⟨der, h, -⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.@SET.spki_encode_spec default)
  exact ⟨default, default, der, h, h⟩
'''

HEAD = r'''/-
Satisfiability witnesses for the per-parameter-set theorems. Generated by
trust/witnesses/gen_sets.py; do not edit by hand.
-/
import SpecWitness.Lib

open Aeneas Aeneas.Std Trust SpecWitness
'''

def main():
    out = sys.argv[1]
    with open(out, "w") as f:
        f.write(HEAD)
        for s in SETS:
            f.write(T.replace("@SET", s))

if __name__ == "__main__":
    main()
