import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32Start
import Harness.Sha2.FBatch32Collect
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 24000000 in
theorem hashAll (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (f : Fits i z) (hz : z ≤ 7) (g : Valid d 32) (hms : MemsetOk) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2283c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : d.Reg out i z s)
    (next : ∀ t : State, t.pc = 0x228f84#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2^z) →
      t.readReg64 (.gpr 22#5) = d.seed →
      t.readReg64 (.gpr 24#5) = (s.sp + 256#64) →
      t.readReg64 (.gpr 25#5) = 3#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((s.sp ↦₆₄ 0#64) ∗
       memRegion (s.sp + 8#64) 8 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 32#64) 4 ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 48#64) 16 ∗
       ((s.sp + 64#64) ↦₆₄ d.seed) ∗
       memRegion (s.sp + 72#64) 40 ∗
       ((s.sp + 112#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 128#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       memRegion (s.sp + 144#64) 8 ∗
       ((s.sp + 152#64) ↦₆₄ d.skp) ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 164#64) 4 ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 192#64) 64 ∗
       ((s.sp + 256#64) ↦ₛ rows (hashed d) (i*2^z) (2^z)) ∗
       ((s.sp + 256#64 + BitVec.ofNat 64 (64*(2^z))) ↦ₛ List.replicate (64*(128-(2^z))) 0#8) ∗
       ((s.sp + 8448#64) ↦ₛ enc32 (lanes (i*2^z) 0 (2^z))) ∗
       ((s.sp + 8960#64) ↦ₛ enc32 (lanes (i*2^z) 1 (2^z))) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 9472 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post := by
  have h := wide hz
  refine Harness.Sha2.Sched.pre_eq ?_ (prepareStack s d out i z f hz hms
    (((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (leaves u d hms hmc (i*2^z) z (2^z) g hz rfl
    (by simpa only [Nat.sub_zero] using f.range (Nat.zero_le z))
    (memRegion (s.sp + 8#64) 8 ∗
       memRegion (s.sp + 32#64) 4 ∗
       memRegion (s.sp + 48#64) 16 ∗
       memRegion (s.sp + 72#64) 40 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 164#64) 4 ∗
       memRegion (s.sp + 192#64) 64 ∗
       (s.sp ↦₆₄ 0#64) ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 112#64) ↦₆₄ rev64 d.tree) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ 0#32) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       ((s.sp + 256#64 + BitVec.ofNat 64 (64*(2^z))) ↦ₛ List.replicate (64*(128-(2^z))) 0#8) ∗ F) target post up ur ua ru ?_)
  · rw [us,show 8192 = 64*(2^z) + 64*(128-2^z) by omega,
      pointsToBytes_replicate_split]
    simp only [Info.A,Shifts,Stride,sepConj_assoc,emp_sepConj]
    try frame_perm
  intro t tp tr ta ts t21 t22 t24 t25 ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) t21 t22 (by rw [← us];exact t24) t25 (ct.trans cu))
  rw [us]
  simp only [Info.A,Shifts,sepConj_assoc]
  try frame_perm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 24000000 in
theorem treeLeaves (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (f : Fits i z) (hz : z ≤ 7) (g : Valid d 32) (hms : MemsetOk) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2283c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : d.Reg out i z s)
    (next : ∀ t : State, t.pc = 0x2297bc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2^z) →
      t.readReg64 (.gpr 22#5) = d.seed →
      t.readReg64 (.gpr 25#5) = 3#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((s.sp ↦₆₄ 0#64) ∗
       memRegion (s.sp + 8#64) 8 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 32#64) 4 ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 48#64) 16 ∗
       ((s.sp + 64#64) ↦₆₄ d.seed) ∗
       memRegion (s.sp + 72#64) 40 ∗
       ((s.sp + 112#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 128#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       memRegion (s.sp + 144#64) 8 ∗
       ((s.sp + 152#64) ↦₆₄ d.skp) ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 164#64) 4 ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 192#64) 64 ∗
       ((s.sp + 256#64) ↦ₛ rows (hashed d) (i*2^z) (2^z)) ∗
       ((s.sp + 256#64 + BitVec.ofNat 64 (64*(2^z))) ↦ₛ List.replicate (64*(128-(2^z))) 0#8) ∗
       ((s.sp + 8448#64) ↦ₛ enc32 (lanes (i*2^z) 0 (2^z))) ∗
       ((s.sp + 8960#64) ↦ₛ enc32 (lanes (i*2^z) 1 (2^z))) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       ((s.sp + 9472#64) ↦ₛ rows (leaf d) (i*2^z) (2^z)) ∗
       memRegion (s.sp + BitVec.ofNat 64 (9472+32*(2^z))) (32*(128-(2^z))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 9472 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       memRegion (s.sp + 9472#64) 4096 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (hashAll s d out i z f hz g hms hmc
    (memRegion (s.sp + 9472#64) 4096 ∗ F) target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us u21 u22 u24 u25 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (valueSpace u d hms (2^z)
    ((s.sp ↦₆₄ 0#64) ∗
       memRegion (s.sp + 8#64) 8 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 32#64) 4 ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 48#64) 16 ∗
       ((s.sp + 64#64) ↦₆₄ d.seed) ∗
       memRegion (s.sp + 72#64) 40 ∗
       ((s.sp + 112#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 128#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       memRegion (s.sp + 144#64) 8 ∗
       ((s.sp + 152#64) ↦₆₄ d.skp) ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 164#64) 4 ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 192#64) 64 ∗
       ((s.sp + 256#64) ↦ₛ rows (hashed d) (i*2^z) (2^z)) ∗
       ((s.sp + 256#64 + BitVec.ofNat 64 (64*(2^z))) ↦ₛ List.replicate (64*(128-(2^z))) 0#8) ∗
       ((s.sp + 8448#64) ↦ₛ enc32 (lanes (i*2^z) 0 (2^z))) ∗
       ((s.sp + 8960#64) ↦ₛ enc32 (lanes (i*2^z) 1 (2^z))) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) target post up ur ua u21 u22 (by rw [us];exact u24) u25 ?_)
  · rw [us];frame_perm
  intro v vp vr va vs v21 v22 v24 v25 v28 cv
  refine SepWP.weaken_pre ?_ (gather v d (i*2^z) (2^z) (Nat.two_pow_pos _) (wide hz) hmc
    ((s.sp ↦₆₄ 0#64) ∗
       memRegion (s.sp + 8#64) 8 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 32#64) 4 ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 48#64) 16 ∗
       ((s.sp + 64#64) ↦₆₄ d.seed) ∗
       memRegion (s.sp + 72#64) 40 ∗
       ((s.sp + 112#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 128#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       memRegion (s.sp + 144#64) 8 ∗
       ((s.sp + 152#64) ↦₆₄ d.skp) ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 164#64) 4 ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 192#64) 64 ∗
       ((s.sp + 256#64 + BitVec.ofNat 64 (64*(2^z))) ↦ₛ List.replicate (64*(128-(2^z))) 0#8) ∗
       ((s.sp + 8448#64) ↦ₛ enc32 (lanes (i*2^z) 0 (2^z))) ∗
       ((s.sp + 8960#64) ↦ₛ enc32 (lanes (i*2^z) 1 (2^z))) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) target post vp vr va v21 v22 (by rw [vs];exact v24) v25 (by rw [vs];exact v28) ?_)
  · rw [vs,us]
    refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length
      (a := (s.sp + 9472#64)) (by rw [List.length_replicate] : (List.replicate 4096 0#8).length = 4096)) ?_
    exact Entails.of_eq (by frame_perm)
  intro t tp tr ta ts t21 t22 t25 ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans (vs.trans us))
    t21 t22 t25 (ct.trans (cv.trans cu)))
  rw [vs,us];frame_perm

end Harness.Sha2.FBatch32
