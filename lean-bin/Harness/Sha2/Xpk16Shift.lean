import Harness.Sha2.Xpk16Code
import Harness.Sha2.Xpk16Math
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Sha2.Xpk16Regs
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.ThashVals16
arm64_proof_prelude

theorem shifts (s : State) (sigp : BitVec 64) (len : Nat)
    (tree : BitVec 64) (kp : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218d64#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = tree)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (kp))
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (x26 : s.readReg64 (.gpr 26#5) = sigp)
    (next : ∀ t : State, t.pc = 0x218da4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 (.gpr 8#5) = BitVec.setWidth 64 (be32 kp) →
      t.readReg64 (.gpr 9#5) = 0x200000#64 →
      t.readReg64 (.gpr 19#5) = tree →
      t.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (kp) →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 26#5) = sigp →
      t.readVReg128 0#5 = ((rev64 tree >>> 40) ++ (rev64 tree >>> 32)) →
      t.readVReg128 1#5 = ((rev64 tree >>> 24) ++ (rev64 tree >>> 16)) →
      t.readVReg128 2#5 = ((rev64 tree >>> 8) ++ rev64 tree) →
      t.readVReg128 3#5 = ((rev64 tree >>> 56) ++ (rev64 tree >>> 48)) →
      SepWP Harness.Text.textProg target t
      (Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Tables ∗ F) post := by
  have hcode := xpk16_hasCode
  simp only [Tables] at next ⊢
  wp_sym_steps 16
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm,Vec.rvbe]
  · simp [wp_norm]
  · simpa only [wp_norm] using x19
  · simpa only [wp_norm] using x22
  · simpa only [wp_norm] using x21
  · simpa only [wp_norm] using x26
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]
    rw [Vec.ush2d]; rfl
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]
    rw [Vec.ush2d]; rfl
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]
    rw [Vec.ush2d0]; rfl
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]
    rw [Vec.ush2d]; rfl

end Harness.Sha2.Xpk16
