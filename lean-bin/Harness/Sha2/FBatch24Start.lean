import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch24Counters
import Harness.Sha2.FBatch24Open
import Harness.Sha2.FBatch24Ready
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

set_option maxHeartbeats 20000000 in
theorem prepareStack (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (f : Fits i z) (hz : z ≤ 7) (hms : MemsetOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221d50#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : d.Reg out i z s)
    (next : ∀ t : State, t.pc = 0x222748#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Regs t d (i*2^z) (2^z) 0 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((s.sp ↦₆₄ 0#64) ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       ((s.sp + 16#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 24#64) 4 ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 40#64) 16 ∗
       ((s.sp + 56#64) ↦₆₄ d.seed) ∗
       memRegion (s.sp + 64#64) 16 ∗
       ((s.sp + 80#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 88#64) ↦₆₄ d.ap) ∗
       ((s.sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       memRegion (s.sp + 112#64) 8 ∗
       ((s.sp + 120#64) ↦₆₄ d.skp) ∗
       ((s.sp + 128#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 132#64) 4 ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 152#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 160#64) 64 ∗
       ((s.sp + 224#64) ↦ₛ List.replicate 8192 0#8) ∗
       ((s.sp + 8416#64) ↦ₛ List.replicate 512 0#8) ∗
       ((s.sp + 8928#64) ↦ₛ List.replicate 512 0#8) ∗
       d.A ∗
       Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 9440 ∗
       d.A ∗
       Tables ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (openBlock s d out i z hms f hz
    (memRegion (s.sp + 24#64) 4 ∗
       memRegion (s.sp + 40#64) 16 ∗
       memRegion (s.sp + 64#64) 16 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 160#64) 64 ∗
       memRegion (s.sp + 8416#64) 512 ∗
       memRegion (s.sp + 8928#64) 512 ∗
       memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 28#64) 4 ∗
       memRegion (s.sp + 32#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗
       Tables ∗ F) target post hpc hrun hal r ?_)
  · rw [memRegion_split' (b := s.sp) (N := 9440) (n := 8) (k := 9432)
      (b' := (s.sp + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := (s.sp + 8#64)) (N := 9432) (n := 8) (k := 9424)
      (b' := (s.sp + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 16#64)) (N := 9424) (n := 8) (k := 9416)
      (b' := (s.sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 24#64)) (N := 9416) (n := 4) (k := 9412)
      (b' := (s.sp + 28#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 28#64)) (N := 9412) (n := 4) (k := 9408)
      (b' := (s.sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 9408) (n := 8) (k := 9400)
      (b' := (s.sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 40#64)) (N := 9400) (n := 16) (k := 9384)
      (b' := (s.sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 56#64)) (N := 9384) (n := 8) (k := 9376)
      (b' := (s.sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 64#64)) (N := 9376) (n := 16) (k := 9360)
      (b' := (s.sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 80#64)) (N := 9360) (n := 8) (k := 9352)
      (b' := (s.sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 88#64)) (N := 9352) (n := 8) (k := 9344)
      (b' := (s.sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 96#64)) (N := 9344) (n := 8) (k := 9336)
      (b' := (s.sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 104#64)) (N := 9336) (n := 8) (k := 9328)
      (b' := (s.sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 112#64)) (N := 9328) (n := 8) (k := 9320)
      (b' := (s.sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 120#64)) (N := 9320) (n := 8) (k := 9312)
      (b' := (s.sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 128#64)) (N := 9312) (n := 4) (k := 9308)
      (b' := (s.sp + 132#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 132#64)) (N := 9308) (n := 4) (k := 9304)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 136#64)) (N := 9304) (n := 8) (k := 9296)
      (b' := (s.sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 144#64)) (N := 9296) (n := 8) (k := 9288)
      (b' := (s.sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 152#64)) (N := 9288) (n := 8) (k := 9280)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 160#64)) (N := 9280) (n := 64) (k := 9216)
      (b' := (s.sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 224#64)) (N := 9216) (n := 8) (k := 9208)
      (b' := (s.sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 232#64)) (N := 9208) (n := 8) (k := 9200)
      (b' := (s.sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 240#64)) (N := 9200) (n := 8) (k := 9192)
      (b' := (s.sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 248#64)) (N := 9192) (n := 8) (k := 9184)
      (b' := (s.sp + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 256#64)) (N := 9184) (n := 8) (k := 9176)
      (b' := (s.sp + 264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 264#64)) (N := 9176) (n := 8) (k := 9168)
      (b' := (s.sp + 272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 272#64)) (N := 9168) (n := 8) (k := 9160)
      (b' := (s.sp + 280#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 280#64)) (N := 9160) (n := 8) (k := 9152)
      (b' := (s.sp + 288#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 288#64)) (N := 9152) (n := 8128) (k := 1024)
      (b' := (s.sp + 8416#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 8416#64)) (N := 1024) (n := 512) (k := 512)
      (b' := (s.sp + 8928#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro u up ur ua us u20 u21 u23 u24 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (clearCount u d i z hms hz
    ((s.sp ↦₆₄ 0#64) ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       ((s.sp + 56#64) ↦₆₄ d.seed) ∗
       ((s.sp + 88#64) ↦₆₄ d.ap) ∗
       ((s.sp + 120#64) ↦₆₄ d.skp) ∗
       ((s.sp + 152#64) ↦₆₄ 0#64) ∗
       ((s.sp + 224#64) ↦ₛ List.replicate 8192 0#8) ∗
       d.A ∗
       memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 28#64) 4 ∗
       memRegion (s.sp + 32#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗
       Tables ∗
       memRegion (s.sp + 24#64) 4 ∗
       memRegion (s.sp + 40#64) 16 ∗
       memRegion (s.sp + 64#64) 16 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 160#64) 64 ∗ F) target post up ur ua u20 u21 u23 u24 ?_)
  · rw [us];frame_perm
  intro v vp vr va vs v20 v21 v23 v24 v28 cv
  refine Harness.Sha2.Sched.pre_eq ?_ (ready v d i z f hz
    ((s.sp ↦₆₄ 0#64) ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       ((s.sp + 56#64) ↦₆₄ d.seed) ∗
       ((s.sp + 88#64) ↦₆₄ d.ap) ∗
       ((s.sp + 120#64) ↦₆₄ d.skp) ∗
       ((s.sp + 152#64) ↦₆₄ 0#64) ∗
       ((s.sp + 224#64) ↦ₛ List.replicate 8192 0#8) ∗
       d.A ∗
       ((s.sp + 8416#64) ↦ₛ List.replicate 512 0#8) ∗
       ((s.sp + 8928#64) ↦ₛ List.replicate 512 0#8) ∗
       memRegion (s.sp + 24#64) 4 ∗
       memRegion (s.sp + 40#64) 16 ∗
       memRegion (s.sp + 64#64) 16 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 160#64) 64 ∗ F) target post vp vr va
    v20 v21 v23 v24 v28 ?_)
  · rw [vs,us];frame_perm
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans (vs.trans us)) rt (ct.trans (cv.trans cu)))
  rw [vs,us];frame_perm

end Harness.Sha2.FBatch24
