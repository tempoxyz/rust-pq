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
theorem loadShifts (s : State) (d : Args) (z512 z520 : BitVec 64)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216b64#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x216d04#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 8#5) = BitVec.setWidth 64 (be32 d.kp) →
      t.readReg64 (.gpr 12#5) = d.ap →
      t.readReg64 (.gpr 19#5) = 0#64 →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 21#5) = (s.sp + 2784#64) →
      t.readReg64 (.gpr 22#5) = 31#64 →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (64*d.k) →
      t.readReg64 (.gpr 27#5) = (s.sp + 544#64) →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readVReg128 0#5 = ((rev64 d.tree >>> 40) ++ (rev64 d.tree >>> 32)) →
      t.readVReg128 1#5 = ((rev64 d.tree >>> 24) ++ (rev64 d.tree >>> 16)) →
      t.readVReg128 2#5 = ((rev64 d.tree >>> 8) ++ rev64 d.tree) →
      t.readVReg128 3#5 = ((rev64 d.tree >>> 56) ++ (rev64 d.tree >>> 48)) →
      t.readVReg128 5#5 = 0xffffffe8fffffff0#64 ++ 0xfffffff800000000#64 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       ((s.sp + 512#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 520#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       ((s.sp + 512#64) ↦₆₄ z512) ∗
       ((s.sp + 520#64) ↦₆₄ z520) ∗ F) post := by
  have hcode := fpk16_hasCode
  have pos := g.ap
  have small := g.am
  have hk := g.km
  have nz : BitVec.ofNat 32 d.a ≠ 0#32 := by
    intro e;have := congrArg BitVec.toNat e;simp only [BitVec.toNat_ofNat] at this;omega
  simp only [Tables] at next ⊢
  wp_sym_steps 27
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm,Vec.rvbe]
  · simp [wp_norm]
  · simp [wp_norm]
  · simpa only [wp_norm] using x20
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
    bv_omega
  · simp [wp_norm]
  · simpa only [wp_norm] using x28
  · simpa only [wp_norm] using x29
  · simp [wp_norm]
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false]
    rw [Vec.ush2d]; rfl
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false]
    rw [Vec.ush2d]; rfl
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false]
    rw [Vec.ush2d0]; rfl
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false]
    rw [Vec.ush2d]; rfl
  · simp [wp_norm]

end Path

end Harness.Sha2.Fpk16
