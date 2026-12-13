import Harness.Sha2.Vfy24Code
import Harness.Sha2.Vfy24Layers
import Harness.Sha2.Xpk24Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Shake.Ht16Spec
import Harness.Shake.VfySpec
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)
theorem htStep_fold (p : _root_.Spec.Params) (hf : p.family = .sha2) (hn : p.n = 24) (hl : p.lgw = 4)
    (hp : Nat) (hhp : p.hp = hp) (hp32 : hp < 32) (seed sig : List (BitVec 8)) (X : Nat)
    (hX : X = p.xmssSigBytes) (hq : 1224 + 24 * hp ≤ X)
    (hseed : seed.length = 24) :
    ∀ (js : List Nat) (st : List (BitVec 8) × Nat × Nat), (∀ j ∈ js, j < 2 ^ 32 ∧ j * X + X ≤ sig.length) →
      st.1.length = 24 → st.2.1 < 2 ^ 64 → st.2.2 < 2 ^ 32 →
      js.foldl (htStep seed sig hp X) st = js.foldl (Shake.Ht16.htLayerV p sig seed) st := by
  intro js
  induction js with
  | nil => intro st _ _ _ _; rfl
  | cons j js ih =>
    rintro ⟨node, tree, leaf⟩ hjs hnode ht hleaf
    dsimp only at hnode ht hleaf
    simp only [List.foldl_cons]
    obtain ⟨hj,hjX⟩ : j < 2 ^ 32 ∧ j * X + X ≤ sig.length := hjs j (List.mem_cons_self ..)
    have e : htStep seed sig hp X (node, tree, leaf) j = Shake.Ht16.htLayerV p sig seed (node, tree, leaf) j := by
      simp only [htStep, Shake.Ht16.htLayerV]
      have exactSlice := ProofLib.ByteSlice.slice_length sig (j*X) X hjX
      rw [Xpk24.root_eq p hf hn hl hp hhp hp32 seed (ProofLib.ByteSlice.slice sig (j*X) X)
        node hnode hseed (by omega) (BitVec.ofNat 32 j)
        (BitVec.ofNat 64 tree) (BitVec.ofNat 32 leaf) { _root_.Spec.Adrs.zero with layer := j, tree := tree }
        (by simp only [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_ofNat]; omega)]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hleaf, hX, hhp, ProofLib.ByteSlice.slice]
    rw [e]
    refine ih _ (fun j' hj' => hjs j' (List.mem_cons_of_mem _ hj')) ?_ ?_ ?_
    · rw [← e]; exact Xpk24.root_len _ _ _ _ _ _ _
    · simp only [Shake.Ht16.htLayerV]; exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ht
    · simp only [Shake.Ht16.htLayerV]
      exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) (by omega))

/-- The loop's node after all `d` layers, from layer 0, is the root `_root_.Spec.htVerify` compares. -/
theorem ht_eq_spec (p : _root_.Spec.Params) (hf : p.family = .sha2) (hn : p.n = 24) (hl : p.lgw = 4)
    (hp : Nat) (hhp : p.hp = hp) (hp32 : hp < 32) (hd : p.d < 2 ^ 32)
    (seed sig msg : List (BitVec 8)) (hm : msg.length = 24) (t l : Nat) (ht : t < 2 ^ 64)
    (hl32 : l < 2 ^ 32) (root : List (BitVec 8)) (hseed : seed.length = 24)
    (hsig : p.d * p.xmssSigBytes ≤ sig.length) (hX : p.xmssSigBytes = 1224 + 24*hp) :
    _root_.Spec.htVerify p msg sig seed t l root =
      (((List.range' 0 p.d).foldl (htStep seed sig hp p.xmssSigBytes) (msg, t, l)).1 == root) := by
  rw [Shake.Ht16.htVerify_fold, ← List.range_eq_range', htStep_fold p hf hn hl hp hhp hp32 seed sig _ rfl
    (by omega) hseed (List.range p.d) (msg, t, l) ?_ hm ht hl32]
  intro j hj
  rw [List.mem_range] at hj
  have a := Nat.mul_le_mul_right p.xmssSigBytes (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at a
  exact ⟨by omega,by omega⟩


theorem fold_len (seed htsig : List (BitVec 8)) (hp X : Nat) :
    ∀ (js : List Nat) (st : List (BitVec 8) × Nat × Nat), st.1.length = 24 →
      (js.foldl (htStep seed htsig hp X) st).1.length = 24 := by
  intro js
  induction js with
  | nil => intro st hl;exact hl
  | cons j js ih =>
    intro st _
    rw [List.foldl_cons]
    exact ih _ (Xpk24.root_len ..)

end Harness.Sha2.Vfy24
