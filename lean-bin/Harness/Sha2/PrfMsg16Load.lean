import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.HMsg16Rounds
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

abbrev ShiftTables : SepProp :=
  (0x200220#64 ↦₆₄ᵣ 0x1000000018#64) ∗
       (0x200228#64 ↦₆₄ᵣ 0x1000000018#64) ∗
       (0x200240#64 ↦₆₄ᵣ 0x1800000010#64) ∗
       (0x200248#64 ↦₆₄ᵣ 0x1800000010#64)

theorem half (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    (0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) =
      (0x1244652#64 ↦₁₆ (b1 ++ b0)) ∗
       (0x1244654#64 ↦₁₆ (b3 ++ b2)) ∗
       (0x1244656#64 ↦₁₆ (b5 ++ b4)) ∗
       (0x1244658#64 ↦₁₆ (b7 ++ b6)) ∗
       (0x124465a#64 ↦₁₆ (b9 ++ b8)) ∗
       (0x124465c#64 ↦₁₆ (b11 ++ b10)) ∗
       (0x124465e#64 ↦₁₆ (b13 ++ b12)) ∗
       (0x1244660#64 ↦₁₆ (b15 ++ b14)) := by
  simp only [← pointsToBytes2_eq_pointsTo16,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,
    BitVec.reduceAdd,sepConj_assoc]

set_option maxHeartbeats 18000000 in
theorem keyWords (s : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) (z64 z72 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2155bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x21561c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 15#5) = 0x1244652#64 →
      t.readReg64 (.gpr 16#5) = 0x124465a#64 →
      t.readReg64 (.gpr 8#5) = 0x200000#64 →
      t.readReg64 (.gpr 5#5) = 48#64 →
      t.readVReg128 5#5 = 0x36003600360036#128 →
      t.readVReg128 6#5 = 0x10000000180000001000000018#128 →
      KeepRegsV [20#5, 22#5] s t →
      SepWP Harness.Text.textProg target t
      ((0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ((s.sp + 64#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 72#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ShiftTables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ((s.sp + 64#64) ↦₆₄ z64) ∗
       ((s.sp + 72#64) ↦₆₄ z72) ∗
       ShiftTables ∗ F) post := by
  have hcode := prfMsg16_hasCode
  rw [half] at next ⊢
  simp only [ShiftTables,sepConj_assoc] at next ⊢
  wp_sym_steps 24
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]
    congr 12 <;> bv_slice
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  refine ⟨fun r h => ?_,trivial,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]

end Harness.Sha2.PrfMsg16
