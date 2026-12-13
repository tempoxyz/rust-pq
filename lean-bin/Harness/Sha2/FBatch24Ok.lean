import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch24Return
import Harness.Sha2.FBatch24Parent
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

/-- FORS subtrees of height zero through seven are handled in batches.
The strict bound also covers the exclusive counter end for every lane. -/
def fBatch24Spec : Spec (Info × BitVec 64 × Nat × Nat) where
  pre := fun (d,out,i,z) s0 =>
    ⌜d.Reg out i z s0 ∧ Valid d 24 ∧ Fits i z ∧ z ≤ 7⌝ ∗
      d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       stackFrameAt s0.sp 14688 ∗
       memRegion out 24
  post := fun (d,out,i,z) s0 _ =>
    d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       stackFrameAt s0.sp 14688 ∗
       (out ↦ₛ node d z i)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 36000000 in
theorem fBatch24_ok (hms : MemsetOk) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x221d1c#64 fBatch24Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨d,out,i,z⟩ R s0 hp hr hm ha
  simp only [fBatch24Spec] at hm
  rw [sepConj_assoc,satisfies_pure_sepConj] at hm
  obtain ⟨⟨r,g,f,hz⟩,mem⟩ := hm
  refine ⟨_,mem,?_⟩
  rw [allocation]
  refine Harness.Sha2.Sched.pre_eq ?_ (enter s0 d out i z
    (d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       stackFrameAt (s0.sp - 13888#64) 800 ∗
       memRegion out 24) _ _ hp hr ha r ?_)
  · frame_perm
  intro s sp sr sa ss rs cs
  refine Harness.Sha2.Sched.pre_eq ?_ (drive s d out i z f hz g hms hmc
    (Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) ∗ memRegion out 24) _ _ sp sr sa rs ?_)
  · rw [ss,memRegion_split' (b := (s0.sp - 13888#64)) (N := 13792) (n := 9440) (k := 4352)
      (b' := ((s0.sp - 13888#64) + 9440#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s0.sp - 13888#64) + 9440#64)) (N := 4352) (n := 3072) (k := 1280)
      (b' := ((s0.sp - 13888#64) + 12512#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
  intro u up ur ua us cu
  refine Harness.Sha2.Sched.pre_eq ?_ (writeRoot u d out i z hmc
    (Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) ∗ d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 12512#64) 1280) _ _ up ur ua ?_)
  · rw [us];frame_perm
  intro v vp vr va vs cv
  refine Harness.Sha2.Sched.pre_eq ?_ (finish s0 v
    (d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       stackFrameAt (s0.sp - 13888#64) 800 ∗
       (out ↦ₛ node d z i) ∗
       memRegion (s0.sp - 13888#64) 13792) _ vp vr va (vs.trans (us.trans ss)) (cv.trans (cu.trans cs)) ?_)
  · rw [us,ss,memRegion_split' (b := (s0.sp - 13888#64)) (N := 13792) (n := 9440) (k := 4352)
      (b' := ((s0.sp - 13888#64) + 9440#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s0.sp - 13888#64) + 9440#64)) (N := 4352) (n := 3072) (k := 1280)
      (b' := ((s0.sp - 13888#64) + 12512#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
  intro t _ _ ts ct
  refine ⟨fun h => Satisfies.mono (sepConj_mono_left ?_) h,ts,ct⟩
  simp only [fBatch24Spec]
  refine Entails.trans (sepConj_mono_left (Harness.Shake.Xmss16.saved_frame ..)) ?_
  rw [allocation]
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.FBatch24
