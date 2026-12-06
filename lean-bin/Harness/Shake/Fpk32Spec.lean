/-
`fors_pk_from_sig::<32>`'s output is FIPS 205's `fors_pkFromSig` (Algorithm 17) for the SHAKE
parameter sets with `n = 32`: `fpk32_eq_spec`, as for `n = 16`.
-/
import Harness.Shake.Fpk32Body
import Harness.Shake.Fpk16Spec
open Arm64 ProofLib Harness.Adrs Harness.Shake.Start32

namespace Harness.Shake.Fpk32

theorem block_auth (p : Spec.Params) (hn : p.n = 32) (sig : List (BitVec 8)) (x a jj : Nat)
    (hj : jj < a) :
    Spec.block p ((sig.drop ((x + 1) * 32)).take (a * 32)) jj =
      ProofLib.ByteSlice.slice sig (32 * x + 32 + 32 * jj) 32 := by
  simp only [Spec.block, ProofLib.ByteSlice.slice, hn, List.drop_take, List.take_take,
    List.drop_drop]
  congr 2 <;> omega

theorem block_sk (p : Spec.Params) (hn : p.n = 32) (sig : List (BitVec 8)) (x : Nat) :
    Spec.block p sig x = ProofLib.ByteSlice.slice sig (32 * x) 32 := by
  simp only [Spec.block, ProofLib.ByteSlice.slice, hn, Nat.mul_comm x 32]

/-- The climb as a fold whose state stays `(node, T / 2^j)`: any step that agrees with the code's
on such states gives the same fold. -/
theorem climb_fold (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x a T : Nat)
    (g : List (BitVec 8) × Nat → Nat → List (BitVec 8) × Nat)
    (hg : ∀ jj nd, jj < a → g (nd, T / 2 ^ jj) jj =
      climbF seed layer tree typ kp sig (32 * x + 32) (nd, T / 2 ^ jj) jj) :
    ∀ rem jj nd, jj + rem = a →
      (List.range' jj rem).foldl (climbF seed layer tree typ kp sig (32 * x + 32)) (nd, T / 2 ^ jj) =
        (List.range' jj rem).foldl g (nd, T / 2 ^ jj) := by
  intro rem
  induction rem with
  | zero => intros; rfl
  | succ r ih =>
    intro jj nd hjr
    have hc : climbF seed layer tree typ kp sig (32 * x + 32) (nd, T / 2 ^ jj) jj =
        ((climbF seed layer tree typ kp sig (32 * x + 32) (nd, T / 2 ^ jj) jj).1, T / 2 ^ (jj + 1)) := by
      simp only [climbF, Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [List.range'_succ, List.foldl_cons, List.foldl_cons, hg jj nd (by omega), hc]
    exact ih (jj + 1) _ (by omega)

theorem climb_eq (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32)
    (seed sig node : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = typ.toNat) (hkp : adrs.keypair = kp.toNat)
    (i d a x : Nat) (ha : a < 32) (hT : i * 2 ^ a + d < 2 ^ 32) :
    (climbR seed layer tree typ kp sig (32 * x + 32) 0 a node (i * 2 ^ a + d)).1 =
      Spec.climb p node d (i * 2 ^ a + d) ((sig.drop ((x + 1) * 32)).take (a * 32)) a seed adrs := by
  unfold Spec.climb
  simp only [climbR]
  rw [List.range_eq_range', show (node, i * 2 ^ a + d) = (node, (i * 2 ^ a + d) / 2 ^ 0) from by simp]
  refine congrArg Prod.fst (climb_fold seed layer tree typ kp sig x a (i * 2 ^ a + d) _
    (fun jj nd hj => ?_) a 0 node (by omega))
  have hpar := Fpk16.ti_par i d a jj hj
  have hlt : (i * 2 ^ a + d) / 2 ^ jj / 2 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)) hT
  simp only [climbF, up, Spec.H, hf, hn]
  by_cases h0 : d / 2 ^ jj % 2 = 0
  · have hev : ¬ (i * 2 ^ a + d) / 2 ^ jj % 2 = 1 := by
      generalize (i * 2 ^ a + d) / 2 ^ jj = t at hpar ⊢
      generalize d / 2 ^ jj = u at hpar h0
      omega
    rw [if_pos h0, if_neg hev, Fpk16.adrs_eq adrs layer tree typ kp hla htr hty hkp (jj + 1) _
      (by omega) hlt, block_auth p hn sig x a jj hj]
  · have hodd : ((i * 2 ^ a + d) / 2 ^ jj - 1) / 2 = (i * 2 ^ a + d) / 2 ^ jj / 2 := by
      generalize (i * 2 ^ a + d) / 2 ^ jj = t at hpar ⊢
      generalize d / 2 ^ jj = u at hpar h0
      omega
    have hodd1 : (i * 2 ^ a + d) / 2 ^ jj % 2 = 1 := by
      generalize (i * 2 ^ a + d) / 2 ^ jj = t at hpar ⊢
      generalize d / 2 ^ jj = u at hpar h0
      omega
    rw [if_neg h0, if_pos hodd1, hodd, Fpk16.adrs_eq adrs layer tree typ kp hla htr hty hkp (jj + 1) _
      (by omega) hlt, block_auth p hn sig x a jj hj]

theorem leaf_eq (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32)
    (seed sig : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = typ.toNat) (hkp : adrs.keypair = kp.toNat) (x ti : Nat) (hti : ti < 2 ^ 32) :
    leafN seed layer tree typ kp sig x ti =
      Spec.F p seed { adrs with word2 := 0, word3 := ti } (Spec.block p sig x) := by
  simp only [leafN, Spec.F, hf, hn]
  rw [show (0#32 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
    Fpk16.adrs_eq adrs layer tree typ kp hla htr hty hkp 0 ti (by decide) hti, block_sk p hn]

/-- `fors_pk_from_sig::<32>` computes FIPS 205's `fors_pkFromSig` (SHAKE, `n = 32`) under any
address whose layer, tree, type and key pair are the words the code reads. -/
theorem fpk32_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32)
    (seed sig md : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = typ.toNat) (hkp : adrs.keypair = kp.toNat)
    (a K : Nat) (ha : a < 32) (hpa : p.a = a) (hpk : p.k = K) (hKa : K * 2 ^ a ≤ 2 ^ 32) :
    Sponge.finishRef (rootsSt seed layer tree typ kp sig (Fpk16.digits md a K) a K).1
        (rootsSt seed layer tree typ kp sig (Fpk16.digits md a K) a K).2 32 =
      Spec.forsPkFromSig p sig md seed adrs := by
  simp only [rootsSt, tStart, result]
  rw [← Sponge.absorbL_append, ← Sponge.shake256_eq]
  simp only [Spec.forsPkFromSig, Spec.T, hf, hn, hpa, hpk]
  rw [Fpk16.adrs_roots adrs layer tree kp hla htr hkp]
  congr 2
  simp only [rootsFrom]
  rw [List.range_eq_range']
  refine Fpk16.flatMap_congr' fun j hj => ?_
  have hjK : j < K := by simp [List.mem_range'] at hj; omega
  have hl : j < (Fpk16.digits md a K).length := by rw [Fpk16.b2bGo_length]; exact hjK
  have hdlt : (Fpk16.digits md a K)[j] < 2 ^ a := Fpk16.b2bGo_lt md a K 0 0 0 _ (List.getElem_mem hl)
  have hgd : (Fpk16.digits md a K).getD j 0 = (Spec.base2b md a K)[j]! := by
    simp only [Spec.base2b, Fpk16.digits, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
    rfl
  have hd : (Spec.base2b md a K)[j]! < 2 ^ a := by
    simp only [Spec.base2b, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl,
      Option.getD_some]
    exact hdlt
  have hT : j * 2 ^ a + (Spec.base2b md a K)[j]! < 2 ^ 32 := by
    have h1 : (j + 1) * 2 ^ a ≤ K * 2 ^ a := Nat.mul_le_mul_right _ hjK
    rw [Nat.succ_mul] at h1
    omega
  simp only [rootN]
  rw [hgd, Nat.add_comm _ (j * 2 ^ a), leaf_eq p hf hn seed sig layer tree typ kp adrs hla htr hty hkp
    _ _ hT, climb_eq p hf hn seed sig _ layer tree typ kp adrs hla htr hty hkp j _ a _ ha hT]

end Harness.Shake.Fpk32
