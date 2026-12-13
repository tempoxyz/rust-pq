import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Xmss
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Vfy16LayerTail
import Harness.Sha2.Vfy16LayerCall
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

set_option maxRecDepth 28000 in
set_option maxHeartbeats 60000000 in
/-- On the last layer the code copies the old message instead of calculating
an unused public key. The layer signature has already been computed. -/
theorem lastCopy (s : State) (msg : List (BitVec 8)) (hmsg : msg.length = 16)
    (z : List (BitVec 8)) (hz : z.length = 16) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214da4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x214e3c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 520#64) ↦ₛ msg) ∗
       ((s.sp + 4848#64) ↦ₛ msg) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 520#64) ↦ₛ msg) ∗
       ((s.sp + 4848#64) ↦ₛ z) ∗ F) post := by
  have hcode := sign16_hasCode
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, rfl⟩ := Shake.Climb16.len16 msg hmsg
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, rfl⟩ := Shake.Climb16.len16 z hz
  rw [Shake.Climb16.split16 (s.sp + 4848#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64]
  simp only [pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.add_assoc,BitVec.reduceAdd]
  wp_sym_steps 38
  rw [pointsTo64_eq_pointsToBytes (s.sp + 4848#64),
    pointsTo64_eq_pointsToBytes (s.sp + 4856#64)]
  have sw32 (b : BitVec 8) : BitVec.setWidth 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by bv_omega
  have sw64 (b : BitVec 8) : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.zeroExtend 64 b)) = BitVec.zeroExtend 64 b := by bv_omega
  rw [sw64 c14, sw32 c12, sw32 c13, sw32 c15]
  first | rw [Shake.Ht16.gather_lo] | rw [Shake.Ht16.gather_mid]
  first | rw [Shake.Ht16.gather_lo] | rw [Shake.Ht16.gather_mid]
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_)
  · rw [Shake.Climb16.split16 (s.sp + 4848#64)]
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

theorem lastRoot (s : State) (msg : List (BitVec 8)) (hmsg : msg.length = 16) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214da4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x214e3c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 520#64) ↦ₛ msg) ∗
       ((s.sp + 4848#64) ↦ₛ msg) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 520#64) ↦ₛ msg) ∗
       memRegion (s.sp + 4848#64) 16 ∗ F) post := by
  refine SepWP.memRegion_bytes (s.sp + 4848#64) 16 (by decide) (by sep_focus) ?_
  intro z hz
  refine Harness.Sha2.Sched.pre_eq ?_ (lastCopy s msg hmsg z hz F target post hpc hrun hal next)
  frame_perm

end Harness.Sha2.Sign16
