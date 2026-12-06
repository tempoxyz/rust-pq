/-
`slh_verify_internal::<24>` against FIPS 205 Algorithm 20: what the binary computes, step by step,
is `Spec.slhVerifyInternal` on a valid SHAKE parameter set with `n = 24`.
-/
import Harness.Shake.HMsg24Ok
import Harness.Shake.Fpk24Spec
import Harness.Shake.Ht24Spec
import Harness.Shake.Vfy16Spec
open Arm64 ProofLib

namespace Harness.Shake.Vfy24

open Harness.Shake.Vfy16 (treeB leafB hdiv)

/-- The digest `h_msg` returns. -/
abbrev dig24 (p : Spec.Params) (msg sig pk : List (BitVec 8)) : List (BitVec 8) :=
  Sponge.finishRef (HMsg24.result (sig.take 24) (pk.take 24) ((pk.drop 24).take 24) msg).1
    (HMsg24.result (sig.take 24) (pk.take 24) ((pk.drop 24).take 24) msg).2 p.m

/-- `fors_pk_from_sig`'s output. -/
abbrev forsOut24 (p : Spec.Params) (msg sig pk : List (BitVec 8)) : List (BitVec 8) :=
  Sponge.finishRef
    (Fpk24.rootsSt (pk.take 24) 0#32 (BitVec.ofNat 64 (treeB p (dig24 p msg sig pk))) 3#32
      (BitVec.ofNat 32 (leafB p (dig24 p msg sig pk))) ((sig.drop 24).take p.forsSigBytes)
      (Fpk16.digits ((dig24 p msg sig pk).take p.mdBytes) p.a p.k) p.a p.k).1
    (Fpk24.rootsSt (pk.take 24) 0#32 (BitVec.ofNat 64 (treeB p (dig24 p msg sig pk))) 3#32
      (BitVec.ofNat 32 (leafB p (dig24 p msg sig pk))) ((sig.drop 24).take p.forsSigBytes)
      (Fpk16.digits ((dig24 p msg sig pk).take p.mdBytes) p.a p.k) p.a p.k).2 24

/-- The node the hypertree loop leaves at `sp + 0x70`. -/
abbrev nodeB24 (p : Spec.Params) (msg sig pk : List (BitVec 8)) : List (BitVec 8) :=
  ((List.range' 0 p.d).foldl
    (Ht24.htStep (pk.take 24) (sig.drop (24 + p.forsSigBytes)) p.hp (1224 + 24 * p.hp))
    (forsOut24 p msg sig pk, treeB p (dig24 p msg sig pk), leafB p (dig24 p msg sig pk))).1

theorem len_eq24 (p : Spec.Params) (hn : p.n = 24) (hl : p.lgw = 4) : p.len = 51 := by
  simp only [Spec.Params.len, Spec.Params.len1, Spec.Params.len2, Spec.Params.w, hn, hl]
  decide

theorem xmss_eq24 (p : Spec.Params) (hn : p.n = 24) (hl : p.lgw = 4) :
    p.xmssSigBytes = 1224 + 24 * p.hp := by
  simp only [Spec.Params.xmssSigBytes, len_eq24 p hn hl, hn]; omega

theorem sig_eq24 (p : Spec.Params) (hn : p.n = 24) (hl : p.lgw = 4) (hv : p.Valid) :
    p.sigBytes = 24 + 24 * (p.k * (p.a + 1)) + p.d * ((p.hp + 51) * 24) := by
  simp only [Spec.Params.sigBytes, len_eq24 p hn hl, hn, hv.h_eq]
  rw [Nat.add_comm 1 p.a]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  omega

/-- The verdict the binary computes is FIPS 205's. -/
theorem vfy24_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 24) (hl : p.lgw = 4)
    (hv : p.Valid) (msg sig pk : List (BitVec 8)) (hsig : sig.length = p.sigBytes) :
    Spec.slhVerifyInternal p msg sig pk = (nodeB24 p msg sig pk == (pk.drop 24).take 24) := by
  have hhp := hv.hp_le
  have htr := hv.tree_le
  have hdg : Spec.Hmsg p (sig.take 24) (pk.take 24) ((pk.drop 24).take 24) msg = dig24 p msg sig pk :=
    (HMsg24.hMsg24_eq_spec p hf _ _ _ _).symm
  have hT : Spec.digestTree p (dig24 p msg sig pk) = treeB p (dig24 p msg sig pk) := by
    simp only [Spec.digestTree, treeB, hdiv p hv]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 htr)]
  have hL : Spec.digestLeaf p (dig24 p msg sig pk) = leafB p (dig24 p msg sig pk) := by
    simp only [Spec.digestLeaf, leafB, hdiv p hv]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : p.hp ≤ 64))]
  have hTlt : treeB p (dig24 p msg sig pk) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) htr)
  have hLlt : leafB p (dig24 p msg sig pk) < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hb0 : Spec.block p pk 0 = pk.take 24 := by simp [Spec.block, hn]
  have hb1 : Spec.block p pk 1 = (pk.drop 24).take 24 := by simp [Spec.block, hn]
  have hF := Fpk24.fpk24_eq_spec p hf hn (pk.take 24) ((sig.drop 24).take p.forsSigBytes)
    ((dig24 p msg sig pk).take p.mdBytes) 0#32 (BitVec.ofNat 64 (treeB p (dig24 p msg sig pk))) 3#32
    (BitVec.ofNat 32 (leafB p (dig24 p msg sig pk)))
    { { Spec.Adrs.zero with tree := treeB p (dig24 p msg sig pk) }.setTypeAndClear Spec.FORS_TREE with
      keypair := leafB p (dig24 p msg sig pk) }
    rfl (by simp [Spec.Adrs.setTypeAndClear, Nat.mod_eq_of_lt hTlt]) rfl
    (by simp [Spec.Adrs.setTypeAndClear, Nat.mod_eq_of_lt hLlt])
    p.a p.k (by have := hv.a_le; omega) rfl rfl
    (by
      have h1 : p.k ≤ 35 := hv.k_le
      have h2 : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hv.a_le
      calc p.k * 2 ^ p.a ≤ 35 * 2 ^ 14 := Nat.mul_le_mul h1 h2
        _ ≤ 2 ^ 32 := by decide)
  have hH := Ht24.ht24_eq_spec p hf hn hl p.hp rfl (by omega) (by have := hv.d_le; omega)
    (pk.take 24) (sig.drop (24 + p.forsSigBytes)) (forsOut24 p msg sig pk)
    (Xpk24.finishRef_length _ _ _) (treeB p (dig24 p msg sig pk)) (leafB p (dig24 p msg sig pk)) hTlt hLlt
    ((pk.drop 24).take 24)
  simp only [Spec.slhVerifyInternal, hsig, ne_eq, not_true_eq_false, ↓reduceIte, hb0, hb1, hn, hdg,
    hT, hL]
  rw [← hF, hH, xmss_eq24 p hn hl]

end Harness.Shake.Vfy24
