import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg24
arm64_proof_prelude

namespace Reduce

set_option maxHeartbeats 16000000 in
/-- One pass of the loop body. -/
theorem scheduleStep (s : State) (p : BitVec 64) (i : Nat) (hi : i < 64) (a b c d e : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222ce4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = p)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (8 * i))
    (hnext : ∀ (s' : State) (v : BitVec 64), v = Spec.SHA512.ssig1 d + c + Spec.SHA512.ssig0 b + a →
      s'.pc = (if i + 1 = 64 then 0x222d28#64 else 0x222ce4#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = p → s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (8 * (i + 1)) →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((p + BitVec.ofNat 64 (8 * i)) ↦₆₄ a) ∗ ((p + BitVec.ofNat 64 (8 * i) + 8#64) ↦₆₄ b) ∗
         ((p + BitVec.ofNat 64 (8 * i) + 72#64) ↦₆₄ c) ∗ ((p + BitVec.ofNat 64 (8 * i) + 112#64) ↦₆₄ d) ∗
         ((p + BitVec.ofNat 64 (8 * i) + 128#64) ↦₆₄ v) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((p + BitVec.ofNat 64 (8 * i)) ↦₆₄ a) ∗ ((p + BitVec.ofNat 64 (8 * i) + 8#64) ↦₆₄ b) ∗
       ((p + BitVec.ofNat 64 (8 * i) + 72#64) ↦₆₄ c) ∗ ((p + BitVec.ofNat 64 (8 * i) + 112#64) ↦₆₄ d) ∗
       ((p + BitVec.ofNat 64 (8 * i) + 128#64) ↦₆₄ e) ∗ F) post := by
  have hcode := fBatch24_hasCode
  wp_sym_steps 17
  have h8 : BitVec.ofNat 64 (8 * i) + 8#64 = BitVec.ofNat 64 (8 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine hnext _ _ ?_ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx23]) (by simp [wp_norm, h8]) ?_
  · rw [ror_eq _ 1 (by decide), ror_eq _ 19 (by decide)]
    simp only [Spec.SHA512.ssig0, Spec.SHA512.ssig1]
    ac_rfl
  · simp only [wp_norm]
    rw [h8]
    by_cases h : i = 63
    · subst h; simp
    · have hne : BitVec.ofNat 64 (8 * (i + 1)) ≠ 512#64 := by
        intro heq; have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this; omega
      simp [h, hne]
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem scheduleLoop (p : BitVec 64) (blk : List (BitVec 64)) (hb : blk.length = 16) (r : Nat) :
    ∀ (i : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    i + r = 64 → 0 < r →
    s.pc = 0x222ce4#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 23#5) = p → s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (8 * i) →
    (∀ s' : State, s'.pc = 0x222d28#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s' (cells p 0 (arr blk 64) ∗ F) post) →
    SepWP Harness.Text.textProg target s (cells p 0 (arr blk i) ∗ F) post := by
  induction r with
  | zero => intro i s F target post hr h0; omega
  | succ r ih =>
    intro i s F target post hr _ hpc hrun hal hx23 hx8 hnext
    have hi : i < 64 := by omega
    rw [focus5 p (arr blk i) i _ _ _ _ _ (arr_get blk hb i i (by omega)) (arr_get blk hb i (i + 1) (by omega))
      (arr_get blk hb i (i + 9) (by omega)) (arr_get blk hb i (i + 14) (by omega)) (arr_get16 blk hb i hi)]
    refine C512.pre_eq (by simp only [sepConj_assoc]) (scheduleStep s p i hi ((W blk i)[i]!) ((W blk i)[i + 1]!)
      ((W blk i)[i + 9]!) ((W blk i)[i + 14]!) 0#64 (cells p 0 (holes (arr blk i) i) ∗ F) target post
      hpc hrun hal hx23 hx8 ?_)
    intro s1 v hv hpc1 hrun1 hal1 hsp1 h8 h9 hk1
    subst hv
    have heq := focus5 p ((arr blk i).set (i + 16) (some (Spec.SHA512.ssig1 (W blk i)[i + 14]! + (W blk i)[i + 9]! +
      Spec.SHA512.ssig0 (W blk i)[i + 1]! + (W blk i)[i]!))) i _ _ _ _ _
      (by rw [List.getElem?_set_ne (by omega)]; exact arr_get blk hb i i (by omega))
      (by rw [List.getElem?_set_ne (by omega)]; exact arr_get blk hb i (i + 1) (by omega))
      (by rw [List.getElem?_set_ne (by omega)]; exact arr_get blk hb i (i + 9) (by omega))
      (by rw [List.getElem?_set_ne (by omega)]; exact arr_get blk hb i (i + 14) (by omega))
      (by rw [List.getElem?_set_self (by simp [arr, W_length, hb]; omega)])
    rw [holes_set, arr_succ blk hb i hi] at heq
    by_cases hlast : i + 1 = 64
    · simp only [hlast, ↓reduceIte] at hpc1
      have h64 : arr blk (i + 1) = arr blk 64 := by rw [hlast]
      rw [h64] at heq
      refine C512.pre_eq (by rw [heq]; simp only [sepConj_assoc]) (hnext s1 hpc1 hrun1 hal1 hsp1 hk1)
    · simp only [hlast, ↓reduceIte] at hpc1
      refine C512.pre_eq (by rw [heq]; simp only [sepConj_assoc])
        (ih (i + 1) s1 F target post (by omega) (by omega) hpc1 hrun1 hal1 h8 h9 ?_)
      intro s' hpc' hrun' hal' hsp' hk'
      exact hnext s' hpc' hrun' hal' (hsp'.trans hsp1) (hk1.trans hk')

end Reduce

end Harness.Sha2.FBatch24
