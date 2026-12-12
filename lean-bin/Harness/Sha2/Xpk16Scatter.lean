import Harness.Sha2.Xpk16Code
import Harness.Sha2.Xpk16Math
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Sha2.Xpk16Shift
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem scatter (s : State) (sigp : BitVec 64) (len : Nat)
    (tree : BitVec 64) (kp : BitVec 32)
    (z64 z72 z80 z88 z96 z104 z112 z120 z128 z136 : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218de0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = 0#64)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (kp))
    (x24 : s.readReg64 (.gpr 24#5) = 18446744073709549376#64)
    (x26 : s.readReg64 (.gpr 26#5) = sigp)
    (v0 : s.readVReg128 0#5 = 0#64 ++ rev64 tree)
    (v1 : s.readVReg128 1#5 = 0#64 ++ (((be32 kp).extractLsb' 24 16) ++ ((be32 kp).extractLsb' 16 16) ++ ((be32 kp).extractLsb' 8 16) ++ ((be32 kp).extractLsb' 0 16)))
    (next : ∀ (t : State) (c64 c72 c80 c88 c96 c104 c112 c120 c128 c136 : BitVec 64),
      t.pc = 0x218e18#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Regs t sigp len tree kp 0 →
      c64 = (rev64 tree >>> 24) →
      c72 = (rev64 tree >>> 40) →
      c80 = BitVec.setWidth 64 (((be32 kp).extractLsb' 8 16)) →
      c88 = 0#64 →
      c96 = BitVec.setWidth 64 (((be32 kp).extractLsb' 16 16)) →
      c104 = 0#64 →
      c112 = BitVec.setWidth 64 (((be32 kp).extractLsb' 24 16)) →
      c120 = 0#64 →
      c128 = (((be32 kp).extractLsb' 24 16) ++ ((be32 kp).extractLsb' 16 16) ++ ((be32 kp).extractLsb' 8 16) ++ ((be32 kp).extractLsb' 0 16)) →
      c136 = 0#64 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 64#64) ↦₆₄ c64) ∗
       ((s.sp + 72#64) ↦₆₄ c72) ∗
       ((s.sp + 80#64) ↦₆₄ c80) ∗
       ((s.sp + 88#64) ↦₆₄ c88) ∗
       ((s.sp + 96#64) ↦₆₄ c96) ∗
       ((s.sp + 104#64) ↦₆₄ c104) ∗
       ((s.sp + 112#64) ↦₆₄ c112) ∗
       ((s.sp + 120#64) ↦₆₄ c120) ∗
       ((s.sp + 128#64) ↦₆₄ c128) ∗
       ((s.sp + 136#64) ↦₆₄ c136) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 64#64) ↦₆₄ z64) ∗
       ((s.sp + 72#64) ↦₆₄ z72) ∗
       ((s.sp + 80#64) ↦₆₄ z80) ∗
       ((s.sp + 88#64) ↦₆₄ z88) ∗
       ((s.sp + 96#64) ↦₆₄ z96) ∗
       ((s.sp + 104#64) ↦₆₄ z104) ∗
       ((s.sp + 112#64) ↦₆₄ z112) ∗
       ((s.sp + 120#64) ↦₆₄ z120) ∗
       ((s.sp + 128#64) ↦₆₄ z128) ∗
       ((s.sp + 136#64) ↦₆₄ z136) ∗ F) post := by
  have hcode := xpk16_hasCode
  wp_sym_steps 14
  refine next _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> first | assumption | rfl
  all_goals try rfl
  all_goals
    try simp only [wp_norm]
    try simp (config := {decide := true}) only [evalSimdDupScalar,getSimdLane,ite_true,ite_false,BitVec.toNat_ofNat,Nat.reduceMod,Nat.reducePow,Nat.reduceShiftRight,Nat.reduceMul,
      show 1#128 <<< (16 : Nat) - 1#128 = 65535#128 from rfl]
    clear hpc hrun hal hcode next x20 x22 x24 x26 v0 v1
    bv_slice

end Harness.Sha2.Xpk16
