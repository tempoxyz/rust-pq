import Harness.Sha2.Thash32Code
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Kg32Specs
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Thash32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
theorem shift (s : State) (a : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228194#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x23 : s.readReg64 (.gpr 23#5) = a)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 w3)
    (x26 : s.readReg64 (.gpr 26#5) = tree)
    (next : ∀ t : State, t.pc = 0x2281e0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readVReg128 0#5 = ((rev64 tree >>> 40) ++ (rev64 tree >>> 32)) →
      t.readVReg128 1#5 = ((rev64 tree >>> 24) ++ (rev64 tree >>> 16)) →
      t.readVReg128 3#5 = ((rev64 tree >>> 8) ++ rev64 tree) →
      t.readVReg128 4#5 = ((rev64 tree >>> 56) ++ (rev64 tree >>> 48)) →
      t.readVReg128 2#5 = 0#64 ++ be32 w2 ++ be32 kp →
      t.readReg64 (.gpr 8#5) = BitVec.zeroExtend 64 typ ||| BitVec.zeroExtend 64 kp <<< 32 →
      t.readReg64 (.gpr 9#5) = BitVec.setWidth 64 (be32 w3) →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗ F) post := by
  have hcode := thash32_hasCode
  simp only [Ad,Tables,Tab2] at next ⊢
  wp_sym_steps 11
  rw [join64]
  wp_sym_steps 1
  rw [← join64]
  wp_sym_steps 7
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]; first | (rw [Vec.ush2d]; rfl) | (rw [Vec.ush2d0]; rfl)
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]; first | (rw [Vec.ush2d]; rfl) | (rw [Vec.ush2d0]; rfl)
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]; first | (rw [Vec.ush2d]; rfl) | (rw [Vec.ush2d0]; rfl)
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]; first | (rw [Vec.ush2d]; rfl) | (rw [Vec.ush2d0]; rfl)
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false]
    clear next x23 x25 x26 hpc hal hrun hcode
    vq2
  · simp [wp_norm]
  · simp [wp_norm, Vec.rvbe]
  · k_stepped10

end Harness.Sha2.Thash32
