/-
`fors_pk_from_sig::<16>`'s output is FIPS 205's `fors_pkFromSig` (Algorithm 17) for the SHAKE
parameter sets with `n = 16`: `fpk16_eq_spec`. The code climbs on the parity of the tree index
`ti = i·2^a + d`; the standard on the parity of the digit `d`; below height `a` they agree.
-/
import Harness.Shake.Fpk16Body
open Arm64 ProofLib Harness.Adrs Harness.Shake.Start16

namespace Harness.Shake.Fpk16

theorem adrs_eq (adrs : Spec.Adrs) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = typ.toNat) (hkp : adrs.keypair = kp.toNat) (u v : Nat)
    (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) :
    toSpec layer tree typ kp (BitVec.ofNat 32 u) (BitVec.ofNat 32 v) =
      { adrs with word2 := u, word3 := v } := by
  obtain ⟨l, t, ty, k, w2, w3⟩ := adrs
  simp only at hla htr hty hkp
  simp [toSpec, hla, htr, hty, hkp, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]

theorem adrs_roots (adrs : Spec.Adrs) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hkp : adrs.keypair = kp.toNat) :
    toSpec layer tree 4#32 kp 0#32 0#32 =
      { adrs.setTypeAndClear Spec.FORS_ROOTS with keypair := adrs.keypair } := by
  obtain ⟨l, t, ty, k, w2, w3⟩ := adrs
  simp only at hla htr hkp
  simp [toSpec, Spec.Adrs.setTypeAndClear, Spec.FORS_ROOTS, hla, htr, hkp]

/-- Below height `a` the tree index and the digit have the same bits. -/
theorem ti_par (i d a jj : Nat) (hj : jj < a) :
    ((i * 2 ^ a + d) / 2 ^ jj) % 2 = (d / 2 ^ jj) % 2 := by
  have hp : 2 ^ a = 2 * 2 ^ (a - jj - 1) * 2 ^ jj := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  rw [hp, show i * (2 * 2 ^ (a - jj - 1) * 2 ^ jj) + d = d + (2 * (i * 2 ^ (a - jj - 1))) * 2 ^ jj
      from by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm],
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos jj), Nat.add_mul_mod_self_left]

theorem block_auth (p : Spec.Params) (hn : p.n = 16) (sig : List (BitVec 8)) (x a jj : Nat)
    (hj : jj < a) :
    Spec.block p ((sig.drop ((x + 1) * 16)).take (a * 16)) jj =
      ProofLib.ByteSlice.slice sig (16 * x + 16 + 16 * jj) 16 := by
  simp only [Spec.block, ProofLib.ByteSlice.slice, hn, List.drop_take, List.take_take,
    List.drop_drop]
  congr 2 <;> omega

theorem block_sk (p : Spec.Params) (hn : p.n = 16) (sig : List (BitVec 8)) (x : Nat) :
    Spec.block p sig x = ProofLib.ByteSlice.slice sig (16 * x) 16 := by
  simp only [Spec.block, ProofLib.ByteSlice.slice, hn, Nat.mul_comm x 16]

theorem flatMap_congr' {α : Type} {l : List Nat} {f g : Nat → List α} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- The climb as a fold whose state stays `(node, T / 2^j)`: any step that agrees with the code's
on such states gives the same fold. -/
theorem climb_fold (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x a T : Nat)
    (g : List (BitVec 8) × Nat → Nat → List (BitVec 8) × Nat)
    (hg : ∀ jj nd, jj < a → g (nd, T / 2 ^ jj) jj =
      climbF seed layer tree typ kp sig (16 * x + 16) (nd, T / 2 ^ jj) jj) :
    ∀ rem jj nd, jj + rem = a →
      (List.range' jj rem).foldl (climbF seed layer tree typ kp sig (16 * x + 16)) (nd, T / 2 ^ jj) =
        (List.range' jj rem).foldl g (nd, T / 2 ^ jj) := by
  intro rem
  induction rem with
  | zero => intros; rfl
  | succ r ih =>
    intro jj nd hjr
    have hc : climbF seed layer tree typ kp sig (16 * x + 16) (nd, T / 2 ^ jj) jj =
        ((climbF seed layer tree typ kp sig (16 * x + 16) (nd, T / 2 ^ jj) jj).1, T / 2 ^ (jj + 1)) := by
      simp only [climbF, Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [List.range'_succ, List.foldl_cons, List.foldl_cons, hg jj nd (by omega), hc]
    exact ih (jj + 1) _ (by omega)

theorem climb_eq (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16)
    (seed sig node : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = typ.toNat) (hkp : adrs.keypair = kp.toNat)
    (i d a x : Nat) (ha : a < 32) (hT : i * 2 ^ a + d < 2 ^ 32) :
    (climbR seed layer tree typ kp sig (16 * x + 16) 0 a node (i * 2 ^ a + d)).1 =
      Spec.climb p node d (i * 2 ^ a + d) ((sig.drop ((x + 1) * 16)).take (a * 16)) a seed adrs := by
  unfold Spec.climb
  simp only [climbR]
  rw [List.range_eq_range', show (node, i * 2 ^ a + d) = (node, (i * 2 ^ a + d) / 2 ^ 0) from by simp]
  refine congrArg Prod.fst (climb_fold seed layer tree typ kp sig x a (i * 2 ^ a + d) _
    (fun jj nd hj => ?_) a 0 node (by omega))
  have hpar := ti_par i d a jj hj
  have hlt : (i * 2 ^ a + d) / 2 ^ jj / 2 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)) hT
  simp only [climbF, up, Spec.H, hf, hn]
  by_cases h0 : d / 2 ^ jj % 2 = 0
  · have hev : ¬ (i * 2 ^ a + d) / 2 ^ jj % 2 = 1 := by
      generalize (i * 2 ^ a + d) / 2 ^ jj = t at hpar ⊢
      generalize d / 2 ^ jj = u at hpar h0
      omega
    rw [if_pos h0, if_neg hev, adrs_eq adrs layer tree typ kp hla htr hty hkp (jj + 1) _
      (by omega) hlt, block_auth p hn sig x a jj hj]
  · have hodd : ((i * 2 ^ a + d) / 2 ^ jj - 1) / 2 = (i * 2 ^ a + d) / 2 ^ jj / 2 := by
      generalize (i * 2 ^ a + d) / 2 ^ jj = t at hpar ⊢
      generalize d / 2 ^ jj = u at hpar h0
      omega
    have hodd1 : (i * 2 ^ a + d) / 2 ^ jj % 2 = 1 := by
      generalize (i * 2 ^ a + d) / 2 ^ jj = t at hpar ⊢
      generalize d / 2 ^ jj = u at hpar h0
      omega
    rw [if_neg h0, if_pos hodd1, hodd, adrs_eq adrs layer tree typ kp hla htr hty hkp (jj + 1) _
      (by omega) hlt, block_auth p hn sig x a jj hj]

theorem leaf_eq (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16)
    (seed sig : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = typ.toNat) (hkp : adrs.keypair = kp.toNat) (x ti : Nat) (hti : ti < 2 ^ 32) :
    leafN seed layer tree typ kp sig x ti =
      Spec.F p seed { adrs with word2 := 0, word3 := ti } (Spec.block p sig x) := by
  simp only [leafN, Spec.F, hf, hn]
  rw [show (0#32 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
    adrs_eq adrs layer tree typ kp hla htr hty hkp 0 ti (by decide) hti, block_sk p hn]

/-- `fors_pk_from_sig::<16>` computes FIPS 205's `fors_pkFromSig` (SHAKE, `n = 16`) under any
address whose layer, tree, type and key pair are the words the code reads. -/
theorem fpk16_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16)
    (seed sig md : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = typ.toNat) (hkp : adrs.keypair = kp.toNat)
    (a K : Nat) (ha : a < 32) (hpa : p.a = a) (hpk : p.k = K) (hKa : K * 2 ^ a ≤ 2 ^ 32) :
    Sponge.finishRef (rootsSt seed layer tree typ kp sig (digits md a K) a K).1
        (rootsSt seed layer tree typ kp sig (digits md a K) a K).2 16 =
      Spec.forsPkFromSig p sig md seed adrs := by
  simp only [rootsSt, tStart, result]
  rw [← Sponge.absorbL_append, ← Sponge.shake256_eq]
  simp only [Spec.forsPkFromSig, Spec.T, hf, hn, hpa, hpk]
  rw [adrs_roots adrs layer tree kp hla htr hkp]
  congr 2
  simp only [rootsFrom]
  rw [List.range_eq_range']
  refine flatMap_congr' fun j hj => ?_
  have hjK : j < K := by simp [List.mem_range'] at hj; omega
  have hl : j < (digits md a K).length := by rw [b2bGo_length]; exact hjK
  have hdlt : (digits md a K)[j] < 2 ^ a := b2bGo_lt md a K 0 0 0 _ (List.getElem_mem hl)
  have hgd : (digits md a K).getD j 0 = (Spec.base2b md a K)[j]! := by
    simp only [Spec.base2b, digits, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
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

end Harness.Shake.Fpk16
