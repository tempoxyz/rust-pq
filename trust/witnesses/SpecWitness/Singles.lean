/-
Satisfiability witnesses for the theorems outside the per-parameter-set families. Those stated
for any parameter set are witnessed at sha2_128s.
-/
import SpecWitness.Lib

open Aeneas Aeneas.Std Trust SpecWitness

/-! ## Length-only hypotheses -/

theorem Witness.Ct.Shake.xof : speclock_goal% Ct.Shake.xof := ⟨e0, e0, e0, e0, rfl, rfl⟩
theorem Witness.Ct.Theorems.generic.keygen_ct : speclock_goal% Ct.Theorems.generic.keygen_ct :=
  ⟨16#usize, P, e0, e0, e0, e0, e0, e0, rfl, rfl, rfl⟩
theorem Witness.Ct.Theorems.generic.keygen_internal_ct : speclock_goal% Ct.Theorems.generic.keygen_internal_ct :=
  ⟨16#usize, P, default, default, default, default, default, default, e0, e0, e0, e0, rfl, rfl⟩
theorem Witness.Ct.Theorems.generic.keygen_internal_trace :
    speclock_goal% Ct.Theorems.generic.keygen_internal_trace :=
  ⟨16#usize, P, hp, default, default, default, default, default, default, bz 64, bz 32, bz 64, bz 32,
    by simp, by simp, by simp, by simp⟩
theorem Witness.Ct.Shake.keygen_trace : speclock_goal% Ct.Shake.keygen_trace :=
  ⟨16#usize, P, hp, bz 48, bz 48, bz 64, bz 64, bz 32, bz 32,
    by simp, by simp, by simp, by simp, by simp, by simp⟩
theorem Witness.Ct.Theorems.sha256_trace_eq : speclock_goal% Ct.Theorems.sha256_trace_eq := ⟨e0, e0, rfl, room0 _⟩
theorem Witness.Ct.Theorems.sha512_trace_eq : speclock_goal% Ct.Theorems.sha512_trace_eq := ⟨e0, e0, rfl, e0_144⟩
theorem Witness.slhdsa.sha256_correct : speclock_goal% slhdsa.sha256_correct := ⟨e0, room0 _⟩
theorem Witness.slhdsa.sha512_correct : speclock_goal% slhdsa.sha512_correct := ⟨e0, e0_144⟩
theorem Witness.slhdsa.enc_der_encode_spec : speclock_goal% slhdsa.enc_der_encode_spec :=
  ⟨e0, e0, e0, by simp⟩
theorem Witness.slhdsa.adapter_append_spec : speclock_goal% slhdsa.adapter_append_spec :=
  ⟨alloc.vec.Vec.new U8, e0, by simp⟩

/-! ## Rejection paths: a wrong length or a long context -/

theorem Witness.slhdsa.adapter_keygen_seeds_panic : speclock_goal% slhdsa.adapter_keygen_seeds_panic :=
  ⟨16#usize, P, e0, e0, e0, e0, e0, by simp⟩
theorem Witness.slhdsa.adapter_randomizer_panic : speclock_goal% slhdsa.adapter_randomizer_panic :=
  ⟨16#usize, e0, e0, by simp⟩
theorem Witness.slhdsa.slh_verify_rejects_signature_length :
    speclock_goal% slhdsa.slh_verify_rejects_signature_length :=
  ⟨16#usize, P, hp, e0, e0, e0, e0, e0_ne_sig⟩
theorem Witness.slhdsa.Shake.slh_verify_rejects_signature_length :
    speclock_goal% slhdsa.Shake.slh_verify_rejects_signature_length :=
  ⟨16#usize, P, hp, e0, e0, e0, e0, e0_ne_sig⟩
theorem Witness.slhdsa.adapter_sign_into_long_ctx : speclock_goal% slhdsa.adapter_sign_into_long_ctx :=
  ⟨16#usize, P, e0, ctx256, e0, false, e0, e0, ctx256_long⟩
theorem Witness.Ct.Sign.slh_sign_long_ctx : speclock_goal% Ct.Sign.slh_sign_long_ctx :=
  ⟨16#usize, P, e0, ctx256, e0, default, ctx256_long⟩

theorem skOf_len : (slhdsa_leak.Sim.skOf (bz 32)).length = (bz 64).length := by
  unfold slhdsa_leak.Sim.skOf
  split
  · simp only [Slice.length, Slice.from_val, List.length_append, List.length_replicate, bz_val]
  · rename_i h; exact absurd (by simp only [bz_len]; scalar_tac) h

theorem Witness.Ct.Sign.api_long_ctx : speclock_goal% Ct.Sign.api_long_ctx :=
  ⟨16#usize, P, hp, e0, ctx256, bz 64, by simp, default, bz 32, skOf_len, e0, ctx256_long⟩
theorem Witness.Ct.ShakeSigning.api_long_ctx : speclock_goal% Ct.ShakeSigning.api_long_ctx :=
  ⟨16#usize, P, hp, e0, ctx256, bz 64, by simp, default, bz 32, skOf_len, e0, ctx256_long⟩

/-! ## Correctly sized buffers at sha2_128s -/

theorem Witness.slhdsa.adapter_keygen_seeds_spec : speclock_goal% slhdsa.adapter_keygen_seeds_spec :=
  ⟨16#usize, P, hp, bz 16, bz 16, bz 16, bz 64, bz 32, by simp, by simp, by simp, by simp, by simp⟩
theorem Witness.slhdsa.adapter_randomizer_spec : speclock_goal% slhdsa.adapter_randomizer_spec :=
  ⟨16#usize, P, hp, bz 64, false, e0, by simp, by simp⟩
theorem Witness.slhdsa.adapter_sign_internal_into_spec :
    speclock_goal% slhdsa.adapter_sign_internal_into_spec :=
  ⟨16#usize, P, hp, e0, bz 64, false, e0, sigP, by simp, sigP_len, by simp, room0 _ slack_le⟩
theorem Witness.slhdsa.adapter_sign_into_spec : speclock_goal% slhdsa.adapter_sign_into_spec :=
  ⟨16#usize, P, hp, e0, e0, bz 64, false, e0, sigP, by simp, sigP_len, by simp, room0 _ slack257_le⟩
theorem Witness.slhdsa.adapter_signature_from_spec : speclock_goal% slhdsa.adapter_signature_from_spec :=
  ⟨P, hp.valid, e0, sigP, sigP_len⟩
theorem Witness.slhdsa.adapter_signing_key_from_spec : speclock_goal% slhdsa.adapter_signing_key_from_spec :=
  ⟨16#usize, P, hp, e0, bz 64, bz 32, by simp, by simp⟩
theorem Witness.slhdsa.api_verify_spec : speclock_goal% slhdsa.api_verify_spec :=
  ⟨16#usize, P, hp, e0, e0, e0, bz 32, by simp, room0 _ slack257_le⟩
theorem Witness.slhdsa.generic.keygen_correct : speclock_goal% slhdsa.generic.keygen_correct :=
  ⟨16#usize, P, hp, default, default, default, bz 64, bz 32, by simp, by simp⟩
theorem Witness.slhdsa.generic.sign_correct : speclock_goal% slhdsa.generic.sign_correct :=
  ⟨16#usize, P, hp, e0, e0, bz 64, default, by simp, room0 _ slack257_le⟩
theorem Witness.slhdsa.generic.sign_internal_correct : speclock_goal% slhdsa.generic.sign_internal_correct :=
  ⟨16#usize, P, hp, e0, bz 64, default, by simp, room0 _ slack_le⟩
theorem Witness.slhdsa.generic.verify_correct : speclock_goal% slhdsa.generic.verify_correct :=
  ⟨16#usize, P, hp, e0, e0, e0, bz 32, by simp, room0 _ slack257_le⟩
theorem Witness.slhdsa.generic.verify_internal_correct : speclock_goal% slhdsa.generic.verify_internal_correct :=
  ⟨16#usize, P, hp, e0, e0, bz 32, by simp, room0 _ slack_le⟩
theorem Witness.slhdsa.slh_verify_internal_spec : speclock_goal% slhdsa.slh_verify_internal_spec :=
  ⟨16#usize, P, hp, e0, e0, bz 32, by simp, room0 _ slack_le⟩

/-! ## compat128 (the sha2_128s functions under their older names) -/

theorem Witness.slhdsa.compat128.api_keygen_keyOk : speclock_goal% slhdsa.compat128.api_keygen_keyOk := by
  obtain ⟨r, hr, -⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.sha2_128s.keygen_spec default default default)
  exact ⟨default, default, default, r.1, r.2, hr⟩
theorem Witness.slhdsa.compat128.keygen_keyOk : speclock_goal% slhdsa.compat128.keygen_keyOk := by
  obtain ⟨r, hr, -⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.sha2_128s.slh_keygen_internal_spec default default default)
  exact ⟨default, default, default, r.1, r.2, hr⟩
theorem Witness.slhdsa.compat128.api_sign_correct : speclock_goal% slhdsa.compat128.api_sign_correct :=
  ⟨e0, e0, default, default, room0 _⟩
theorem Witness.slhdsa.compat128.sign_correct : speclock_goal% slhdsa.compat128.sign_correct :=
  ⟨e0, e0, default, default, room0 _⟩
theorem Witness.slhdsa.compat128.api_sign_deterministic_correct :
    speclock_goal% slhdsa.compat128.api_sign_deterministic_correct := ⟨e0, e0, default, room0 _⟩
theorem Witness.slhdsa.compat128.sign_internal_correct : speclock_goal% slhdsa.compat128.sign_internal_correct :=
  ⟨e0, default, default, room0 _⟩
theorem Witness.slhdsa.compat128.verify_correct : speclock_goal% slhdsa.compat128.verify_correct :=
  ⟨e0, e0, e0, default, room0 _⟩
theorem Witness.slhdsa.compat128.api_verify_correct : speclock_goal% slhdsa.compat128.api_verify_correct :=
  ⟨e0, e0, e0, default, room0 _⟩
theorem Witness.slhdsa.compat128.verify_internal_correct :
    speclock_goal% slhdsa.compat128.verify_internal_correct := ⟨e0, e0, default, room0 _⟩

/-! ## Instrumented signing runs that return, at sha2_128s -/

theorem drop_ok : (bz 32).val = List.drop (2 * (16#usize).val) (bz 64).val := by
  simp only [bz_val, List.drop_replicate]; rfl

theorem Witness.Ct.Sign.api_sign : speclock_goal% Ct.Sign.api_sign := by
  obtain ⟨r, hr, hb⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.api_sign_spec P hp e0 e0 (bz 64) default (by simp) (room0 _ slack257_le))
  obtain ⟨sig, rfl⟩ := some_of_map_slhSign hb bytes_e0_len
  have he : (slhdsa_leak.api.sign P e0 e0 (bz 64) (default : Array U8 16#usize)).erase = .ok (some sig) := by
    rw [slhdsa_leak.api.sign.erase_eq]; exact hr
  obtain ⟨t, ht⟩ := _root_.Ct.Leak.erase_eq_ok.mp he
  exact ⟨16#usize, P, hp, e0, e0, bz 64, by simp, default, bz 32, drop_ok, room0 _ slack257_le, sig, t, ht⟩

theorem Witness.Ct.Sign.slh_sign : speclock_goal% Ct.Sign.slh_sign := by
  obtain ⟨r, hr, hb⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.slh_sign_spec P hp e0 e0 (bz 64) default (by simp) (room0 _ slack257_le))
  obtain ⟨sig, rfl⟩ := some_of_map_slhSign hb bytes_e0_len
  have he : (slhdsa_leak.slh.slh_sign P e0 e0 (bz 64) (default : Array U8 16#usize)).erase = .ok (some sig) := by
    rw [slhdsa_leak.slh.slh_sign.erase_eq]; exact hr
  obtain ⟨t, ht⟩ := _root_.Ct.Leak.erase_eq_ok.mp he
  exact ⟨16#usize, P, hp, e0, e0, bz 64, by simp, default, bz 32, drop_ok, room0 _ slack257_le, sig, t, ht⟩

theorem Witness.Ct.Sign.api_sign_deterministic : speclock_goal% Ct.Sign.api_sign_deterministic := by
  obtain ⟨r, hr, hb⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.api_sign_deterministic_spec P hp e0 e0 (bz 64) (by simp) (room0 _ slack257_le))
  obtain ⟨sig, rfl⟩ := some_of_map_slhSign hb bytes_e0_len
  have he : (slhdsa_leak.api.sign_deterministic 16#usize P e0 e0 (bz 64)).erase = .ok (some sig) := by
    rw [slhdsa_leak.api.sign_deterministic.erase_eq]; exact hr
  obtain ⟨t, ht⟩ := _root_.Ct.Leak.erase_eq_ok.mp he
  exact ⟨16#usize, P, hp, e0, e0, bz 64, by simp, bz 32, drop_ok, room0 _ slack257_le, sig, t, ht⟩

theorem Witness.Ct.Sign.sign_internal : speclock_goal% Ct.Sign.sign_internal := by
  obtain ⟨sig, hr, -⟩ := _root_.slhdsa.spec_imp_exists
    (_root_.slhdsa.slh_sign_internal_spec P hp e0 (bz 64) default (by simp) (room0 _ slack_le))
  have he : (slhdsa_leak.slh.slh_sign_internal P e0 (bz 64) (default : Array U8 16#usize)).erase = .ok sig := by
    rw [slhdsa_leak.slh.slh_sign_internal.erase_eq]; exact hr
  obtain ⟨t, ht⟩ := _root_.Ct.Leak.erase_eq_ok.mp he
  exact ⟨16#usize, P, hp, e0, bz 64, by simp, default, bz 32, drop_ok, room0 _ slack_le, sig, t, ht⟩
