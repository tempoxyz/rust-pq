import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch24Regs
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

set_option maxHeartbeats 22000000 in
theorem vectorShift (s : State) (d : Info) (i z : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2226a8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = d.tree)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 z)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 i)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 d.kp)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (2^z))
    (next : ∀ t : State, t.pc = 0x2226e8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 9#5) = rev64 d.tree >>> 56 →
      t.readReg64 (.gpr 10#5) = BitVec.setWidth 64 (be32 d.kp) →
      t.readReg64 (.gpr 12#5) = rev64 d.tree →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 z →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 i →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (2^z) →
      t.readVReg128 0#5 = ((rev64 d.tree >>> 40) ++ (rev64 d.tree >>> 32)) →
      t.readVReg128 1#5 = ((rev64 d.tree >>> 24) ++ (rev64 d.tree >>> 16)) →
      t.readVReg128 2#5 = ((rev64 d.tree >>> 8) ++ rev64 d.tree) →
      t.readVReg128 3#5 = ((rev64 d.tree >>> 56) ++ (rev64 d.tree >>> 48)) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Tables ∗ F) post := by
  have hcode := fBatch24_hasCode
  simp only [Tables] at next ⊢
  wp_sym_steps 16
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm,Vec.rvbe]
  · simp [wp_norm]
  · simp [wp_norm,x21]
  · simp [wp_norm,x23]
  · simp [wp_norm,x28]
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]
    rw [Vec.ush2d];rfl
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]
    rw [Vec.ush2d];rfl
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]
    rw [Vec.ush2d0];rfl
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]
    rw [Vec.ush2d];rfl
  · simp [wp_norm]

end Harness.Sha2.FBatch24
