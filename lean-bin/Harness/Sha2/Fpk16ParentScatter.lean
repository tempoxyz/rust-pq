import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentLatch
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude


namespace Path

set_option maxHeartbeats 28000000 in
theorem scatterKp (s : State) (d : Args) (z368 z376 z384 z392 z400 z408 z432 z440 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216d34#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (v1 : s.readVReg128 1#5 = 0#64 ++ (((be32 d.kp).extractLsb' 24 16) ++ ((be32 d.kp).extractLsb' 16 16) ++ ((be32 d.kp).extractLsb' 8 16) ++ ((be32 d.kp).extractLsb' 0 16))) (r : Header s d 0)
    (next : ∀ t : State, t.pc = 0x216d84#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Header t d 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      ∀ (c368 c376 c384 c392 c400 c408 c432 c440 : BitVec 64),
      c368 = BitVec.setWidth 64 (((be32 d.kp).extractLsb' 8 16)) →
      c376 = 0#64 →
      c384 = BitVec.setWidth 64 (((be32 d.kp).extractLsb' 16 16)) →
      c392 = 0#64 →
      c400 = BitVec.setWidth 64 (((be32 d.kp).extractLsb' 24 16)) →
      c408 = 0#64 →
      c432 = (((be32 d.kp).extractLsb' 24 16) ++ ((be32 d.kp).extractLsb' 16 16) ++ ((be32 d.kp).extractLsb' 8 16) ++ ((be32 d.kp).extractLsb' 0 16)) →
      c440 = 0#64 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 368#64) ↦₆₄ c368) ∗
       ((s.sp + 376#64) ↦₆₄ c376) ∗
       ((s.sp + 384#64) ↦₆₄ c384) ∗
       ((s.sp + 392#64) ↦₆₄ c392) ∗
       ((s.sp + 400#64) ↦₆₄ c400) ∗
       ((s.sp + 408#64) ↦₆₄ c408) ∗
       ((s.sp + 432#64) ↦₆₄ c432) ∗
       ((s.sp + 440#64) ↦₆₄ c440) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 368#64) ↦₆₄ z368) ∗
       ((s.sp + 376#64) ↦₆₄ z376) ∗
       ((s.sp + 384#64) ↦₆₄ z384) ∗
       ((s.sp + 392#64) ↦₆₄ z392) ∗
       ((s.sp + 400#64) ↦₆₄ z400) ∗
       ((s.sp + 408#64) ↦₆₄ z408) ∗
       ((s.sp + 432#64) ↦₆₄ z432) ∗
       ((s.sp + 440#64) ↦₆₄ z440) ∗ F) post := by
  have hcode := fpk16_hasCode
  wp_sym_steps 8
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · obtain ⟨x21,x24,x25,x27,x28,x29,x19,x20,x22⟩ := r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> assumption
  · simp [wp_norm]
  all_goals try rfl
  all_goals
    try simp only [wp_norm]
    try simp (config := {decide := true}) only [evalSimdDupScalar,getSimdLane,ite_true,ite_false,BitVec.toNat_ofNat,Nat.reduceMod,Nat.reducePow,Nat.reduceShiftRight,Nat.reduceMul,
      show 1#128 <<< (16 : Nat) - 1#128 = 65535#128 from rfl]
    clear hpc hrun hal hcode next r v1
    bv_slice

end Path

end Harness.Sha2.Fpk16
