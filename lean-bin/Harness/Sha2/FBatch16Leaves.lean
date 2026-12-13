import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16Start
import Harness.Sha2.FBatch16Collect
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 24000000 in
theorem hashAll (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (f : Fits i z) (hz : z ≤ 7) (g : Valid d 16) (hms : MemsetOk) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a71c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : d.Reg out i z s)
    (next : ∀ t : State, t.pc = 0x21b2c0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (2^z) →
      t.readReg64 (.gpr 22#5) = 3#64 →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z →
      t.readReg64 (.gpr 24#5) = (s.sp + 240#64) →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((s.sp ↦₆₄ 0#64) ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 16#64) 12 ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 40#64) ↦₆₄ d.seed) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (2^z)) ∗
       memRegion (s.sp + 64#64) 32 ∗
       ((s.sp + 96#64) ↦₆₄ d.ap) ∗
       memRegion (s.sp + 104#64) 8 ∗
       ((s.sp + 112#64) ↦₆₄ d.skp) ∗
       memRegion (s.sp + 120#64) 16 ∗
       ((s.sp + 136#64) ↦₆₄ rev64 d.tree >>> 8) ∗
       ((s.sp + 144#64) ↦₆₄ rev64 d.tree >>> 16) ∗
       ((s.sp + 152#64) ↦₆₄ rev64 d.tree >>> 24) ∗
       ((s.sp + 160#64) ↦₆₄ rev64 d.tree >>> 32) ∗
       ((s.sp + 168#64) ↦₆₄ rev64 d.tree >>> 40) ∗
       ((s.sp + 176#64) ↦₆₄ rev64 d.tree >>> 48) ∗
       ((s.sp + 184#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 192#64) 4 ∗
       ((s.sp + 196#64) ↦₃₂ be32 d.kp >>> 8) ∗
       ((s.sp + 200#64) ↦₃₂ be32 d.kp >>> 16) ∗
       ((s.sp + 204#64) ↦₃₂ be32 d.kp >>> 24) ∗
       ((s.sp + 208#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 216#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 220#64) ↦₃₂ 0#32) ∗
       ((s.sp + 224#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 232#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 240#64) ↦ₛ rows (hashed d) (i*2^z) (2^z)) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*(2^z))) ↦ₛ List.replicate (64*(128-(2^z))) 0#8) ∗
       ((s.sp + 8432#64) ↦ₛ enc32 (lanes (i*2^z) 0 (2^z))) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 (lanes (i*2^z) 1 (2^z))) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 9456 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F) post := by
  have h := wide hz
  refine Harness.Sha2.Sched.pre_eq ?_ (prepareStack s d out i z f hz hms
    (((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F) target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (leaves u d hms hmc (i*2^z) z (2^z) g hz rfl
    (by simpa only [Nat.sub_zero] using f.range (Nat.zero_le z))
    (memRegion (s.sp + 16#64) 12 ∗
       memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 64#64) 32 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 120#64) 16 ∗
       memRegion (s.sp + 192#64) 4 ∗
       (s.sp ↦₆₄ 0#64) ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ 0#32) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*(2^z))) ↦ₛ List.replicate (64*(128-(2^z))) 0#8) ∗ F) target post up ur ua ru ?_)
  · rw [us,show 8192 = 64*(2^z) + 64*(128-2^z) by omega,
      pointsToBytes_replicate_split]
    simp only [Info.A,Shifts,Stride,sepConj_assoc]
    try frame_perm
  intro t tp tr ta ts t20 t22 t23 t24 ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) t20 t22 t23 (by rw [← us];exact t24) (ct.trans cu))
  rw [us]
  simp only [Info.A,Shifts,sepConj_assoc]
  try frame_perm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 24000000 in
theorem treeLeaves (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (f : Fits i z) (hz : z ≤ 7) (g : Valid d 16) (hms : MemsetOk) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a71c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : d.Reg out i z s)
    (next : ∀ t : State, t.pc = 0x21baf4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 22#5) = 3#64 →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((s.sp ↦₆₄ 0#64) ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 16#64) 12 ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 40#64) ↦₆₄ d.seed) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (2^z)) ∗
       memRegion (s.sp + 64#64) 32 ∗
       ((s.sp + 96#64) ↦₆₄ d.ap) ∗
       memRegion (s.sp + 104#64) 8 ∗
       ((s.sp + 112#64) ↦₆₄ d.skp) ∗
       memRegion (s.sp + 120#64) 16 ∗
       ((s.sp + 136#64) ↦₆₄ rev64 d.tree >>> 8) ∗
       ((s.sp + 144#64) ↦₆₄ rev64 d.tree >>> 16) ∗
       ((s.sp + 152#64) ↦₆₄ rev64 d.tree >>> 24) ∗
       ((s.sp + 160#64) ↦₆₄ rev64 d.tree >>> 32) ∗
       ((s.sp + 168#64) ↦₆₄ rev64 d.tree >>> 40) ∗
       ((s.sp + 176#64) ↦₆₄ rev64 d.tree >>> 48) ∗
       ((s.sp + 184#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 192#64) 4 ∗
       ((s.sp + 196#64) ↦₃₂ be32 d.kp >>> 8) ∗
       ((s.sp + 200#64) ↦₃₂ be32 d.kp >>> 16) ∗
       ((s.sp + 204#64) ↦₃₂ be32 d.kp >>> 24) ∗
       ((s.sp + 208#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 216#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 220#64) ↦₃₂ 0#32) ∗
       ((s.sp + 224#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 232#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 240#64) ↦ₛ rows (hashed d) (i*2^z) (2^z)) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*(2^z))) ↦ₛ List.replicate (64*(128-(2^z))) 0#8) ∗
       ((s.sp + 8432#64) ↦ₛ enc32 (lanes (i*2^z) 0 (2^z))) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 (lanes (i*2^z) 1 (2^z))) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       ((s.sp + 9456#64) ↦ₛ rows (leaf d) (i*2^z) (2^z)) ∗
       memRegion (s.sp + BitVec.ofNat 64 (9456+16*(2^z))) (16*(128-(2^z))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 9456 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       memRegion (s.sp + 9456#64) 2048 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (hashAll s d out i z f hz g hms hmc
    (memRegion (s.sp + 9456#64) 2048 ∗ F) target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us u20 u22 u23 u24 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (valueSpace u d hms z (2^z)
    ((s.sp ↦₆₄ 0#64) ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 16#64) 12 ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 40#64) ↦₆₄ d.seed) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (2^z)) ∗
       memRegion (s.sp + 64#64) 32 ∗
       ((s.sp + 96#64) ↦₆₄ d.ap) ∗
       memRegion (s.sp + 104#64) 8 ∗
       ((s.sp + 112#64) ↦₆₄ d.skp) ∗
       memRegion (s.sp + 120#64) 16 ∗
       ((s.sp + 136#64) ↦₆₄ rev64 d.tree >>> 8) ∗
       ((s.sp + 144#64) ↦₆₄ rev64 d.tree >>> 16) ∗
       ((s.sp + 152#64) ↦₆₄ rev64 d.tree >>> 24) ∗
       ((s.sp + 160#64) ↦₆₄ rev64 d.tree >>> 32) ∗
       ((s.sp + 168#64) ↦₆₄ rev64 d.tree >>> 40) ∗
       ((s.sp + 176#64) ↦₆₄ rev64 d.tree >>> 48) ∗
       ((s.sp + 184#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 192#64) 4 ∗
       ((s.sp + 196#64) ↦₃₂ be32 d.kp >>> 8) ∗
       ((s.sp + 200#64) ↦₃₂ be32 d.kp >>> 16) ∗
       ((s.sp + 204#64) ↦₃₂ be32 d.kp >>> 24) ∗
       ((s.sp + 208#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 216#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 220#64) ↦₃₂ 0#32) ∗
       ((s.sp + 224#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 232#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 240#64) ↦ₛ rows (hashed d) (i*2^z) (2^z)) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*(2^z))) ↦ₛ List.replicate (64*(128-(2^z))) 0#8) ∗
       ((s.sp + 8432#64) ↦ₛ enc32 (lanes (i*2^z) 0 (2^z))) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 (lanes (i*2^z) 1 (2^z))) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F) target post up ur ua u20 u22 u23 (by rw [us];exact u24) ?_)
  · rw [us];frame_perm
  intro v vp vr va vs v20 v22 v23 v24 v25 cv
  refine SepWP.weaken_pre ?_ (gather v d (i*2^z) (2^z) z (Nat.two_pow_pos _) (wide hz) hmc
    ((s.sp ↦₆₄ 0#64) ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 16#64) 12 ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 40#64) ↦₆₄ d.seed) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (2^z)) ∗
       memRegion (s.sp + 64#64) 32 ∗
       ((s.sp + 96#64) ↦₆₄ d.ap) ∗
       memRegion (s.sp + 104#64) 8 ∗
       ((s.sp + 112#64) ↦₆₄ d.skp) ∗
       memRegion (s.sp + 120#64) 16 ∗
       ((s.sp + 136#64) ↦₆₄ rev64 d.tree >>> 8) ∗
       ((s.sp + 144#64) ↦₆₄ rev64 d.tree >>> 16) ∗
       ((s.sp + 152#64) ↦₆₄ rev64 d.tree >>> 24) ∗
       ((s.sp + 160#64) ↦₆₄ rev64 d.tree >>> 32) ∗
       ((s.sp + 168#64) ↦₆₄ rev64 d.tree >>> 40) ∗
       ((s.sp + 176#64) ↦₆₄ rev64 d.tree >>> 48) ∗
       ((s.sp + 184#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 192#64) 4 ∗
       ((s.sp + 196#64) ↦₃₂ be32 d.kp >>> 8) ∗
       ((s.sp + 200#64) ↦₃₂ be32 d.kp >>> 16) ∗
       ((s.sp + 204#64) ↦₃₂ be32 d.kp >>> 24) ∗
       ((s.sp + 208#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 216#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 220#64) ↦₃₂ 0#32) ∗
       ((s.sp + 224#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 232#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*(2^z))) ↦ₛ List.replicate (64*(128-(2^z))) 0#8) ∗
       ((s.sp + 8432#64) ↦ₛ enc32 (lanes (i*2^z) 0 (2^z))) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 (lanes (i*2^z) 1 (2^z))) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F) target post vp vr va v20 v22 v23 (by rw [vs];exact v24) (by rw [vs];exact v25) ?_)
  · rw [vs,us]
    refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length
      (a := (s.sp + 9456#64)) (by rw [List.length_replicate] : (List.replicate 2048 0#8).length = 2048)) ?_
    exact Entails.of_eq (by frame_perm)
  intro t tp tr ta ts t22 t23 ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans (vs.trans us))
    t22 t23 (ct.trans (cv.trans cu)))
  rw [vs,us];frame_perm

end Harness.Sha2.FBatch16
