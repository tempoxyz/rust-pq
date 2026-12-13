import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32Words
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

set_option maxHeartbeats 16000000 in
theorem ready (s : State) (d : Info) (i z : Nat) (f : Fits i z) (hz : z ≤ 7)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228d18#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.setWidth 64 d.kp)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 z)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2^z))
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 i)
    (x27 : s.readReg64 (.gpr 27#5) = d.tree)
    (next : ∀ t : State, t.pc = 0x228db8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d (i*2^z) (2^z) 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 112#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 128#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 36#64) 4 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       Tables ∗ F) post := by
  have hcode := fBatch32_hasCode
  refine Harness.Sha2.Sched.pre_eq ?_ (vectorShift s d i z
    (memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 36#64) 4 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗ F) target post hpc hrun hal x19 x20 x21 x24 x27 ?_)
  · frame_perm
  intro u up ur ua us u9 u10 u12 u20 u21 u24 v0 v1 v2 v3 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (loadWords u d i z f hz
    (memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       Tables ∗ F) target post up ur ua u9 u10 u12 u20 u21 u24 v0 v1 v2 v3 ?_)
  · rw [us];frame_perm
  intro v vp vr va hvs y8 y21 y22 y23 y24 y25 y26 y28 cv
  have vs := hvs.trans us
  simp only [Tables] at next ⊢
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z136 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [us];try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,vr]
  · unfold State.spAligned at *;simpa [wp_norm] using va
  · simp [wp_norm,vs]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm,Nat.mul_zero] <;> first | assumption | rfl
  · simpa only [wp_norm] using cv.trans cu

end Harness.Sha2.FBatch32
