import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Xmss
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Vfy32LayerTail
import Harness.Sha2.Vfy32LayerCall
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

set_option maxRecDepth 28000 in
set_option maxHeartbeats 60000000 in
/-- On the last layer the code copies the old message instead of calculating
an unused public key. The layer signature has already been computed. -/
theorem lastCopy (s : State) (msg : List (BitVec 8)) (hmsg : msg.length = 32)
    (z : List (BitVec 8)) (hz : z.length = 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22351c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x22364c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 528#64) ↦ₛ msg) ∗
       ((s.sp + 616#64) ↦ₛ msg) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 528#64) ↦ₛ msg) ∗
       ((s.sp + 616#64) ↦ₛ z) ∗ F) post := by
  have hcode := sign32_hasCode
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, rfl⟩ := Shake.Climb32.len32 msg hmsg
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, rfl⟩ := Shake.Climb32.len32 z hz
  rw [Shake.Climb32.split32 (s.sp + 616#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64]
  simp only [pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.add_assoc,BitVec.reduceAdd]
  wp_sym_steps 76
  rw [pointsTo64_eq_pointsToBytes (s.sp + 616#64),
    pointsTo64_eq_pointsToBytes (s.sp + 624#64),
    pointsTo64_eq_pointsToBytes (s.sp + 632#64),
    pointsTo64_eq_pointsToBytes (s.sp + 640#64)]

  first | rw [Shake.Ht16.gather_lo] | rw [Shake.Ht16.gather_mid] | rw [Shake.Climb32.gather_lo] | rw [Shake.Climb32.gather_hi]
  first | rw [Shake.Ht16.gather_lo] | rw [Shake.Ht16.gather_mid] | rw [Shake.Climb32.gather_lo] | rw [Shake.Climb32.gather_hi]
  first | rw [Shake.Ht16.gather_lo] | rw [Shake.Ht16.gather_mid] | rw [Shake.Climb32.gather_lo] | rw [Shake.Climb32.gather_hi]
  first | rw [Shake.Ht16.gather_lo] | rw [Shake.Ht16.gather_mid] | rw [Shake.Climb32.gather_lo] | rw [Shake.Climb32.gather_hi]
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_)
  · rw [Shake.Climb32.split32 (s.sp + 616#64)]
    simp only [pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.add_assoc,BitVec.reduceAdd]
    try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

theorem lastRoot (s : State) (msg : List (BitVec 8)) (hmsg : msg.length = 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22351c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x22364c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 528#64) ↦ₛ msg) ∗
       ((s.sp + 616#64) ↦ₛ msg) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 528#64) ↦ₛ msg) ∗
       memRegion (s.sp + 616#64) 32 ∗ F) post := by
  refine SepWP.memRegion_bytes (s.sp + 616#64) 32 (by decide) (by sep_focus) ?_
  intro z hz
  refine Harness.Sha2.Sched.pre_eq ?_ (lastCopy s msg hmsg z hz F target post hpc hrun hal next)
  frame_perm

end Harness.Sha2.Sign32
