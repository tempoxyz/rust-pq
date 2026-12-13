import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32Counters
import Harness.Sha2.FBatch32Open
import Harness.Sha2.FBatch32Ready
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

set_option maxHeartbeats 20000000 in
theorem prepareStack (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (f : Fits i z) (hz : z ≤ 7) (hms : MemsetOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2283c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : d.Reg out i z s)
    (next : ∀ t : State, t.pc = 0x228db8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Regs t d (i*2^z) (2^z) 0 →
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
       ((s.sp + 256#64) ↦ₛ List.replicate 8192 0#8) ∗
       ((s.sp + 8448#64) ↦ₛ List.replicate 512 0#8) ∗
       ((s.sp + 8960#64) ↦ₛ List.replicate 512 0#8) ∗
       d.A ∗
       Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 9472 ∗
       d.A ∗
       Tables ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (openBlock s d out i z hms f hz
    (memRegion (s.sp + 8#64) 8 ∗
       memRegion (s.sp + 32#64) 4 ∗
       memRegion (s.sp + 48#64) 16 ∗
       memRegion (s.sp + 72#64) 40 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 164#64) 4 ∗
       memRegion (s.sp + 192#64) 64 ∗
       memRegion (s.sp + 8448#64) 512 ∗
       memRegion (s.sp + 8960#64) 512 ∗
       memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 36#64) 4 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       Tables ∗ F) target post hpc hrun hal r ?_)
  · rw [memRegion_split' (b := s.sp) (N := 9472) (n := 8) (k := 9464)
      (b' := (s.sp + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := (s.sp + 8#64)) (N := 9464) (n := 8) (k := 9456)
      (b' := (s.sp + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 16#64)) (N := 9456) (n := 8) (k := 9448)
      (b' := (s.sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 24#64)) (N := 9448) (n := 8) (k := 9440)
      (b' := (s.sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 9440) (n := 4) (k := 9436)
      (b' := (s.sp + 36#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 36#64)) (N := 9436) (n := 4) (k := 9432)
      (b' := (s.sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 40#64)) (N := 9432) (n := 8) (k := 9424)
      (b' := (s.sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 48#64)) (N := 9424) (n := 16) (k := 9408)
      (b' := (s.sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 64#64)) (N := 9408) (n := 8) (k := 9400)
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 72#64)) (N := 9400) (n := 40) (k := 9360)
      (b' := (s.sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 112#64)) (N := 9360) (n := 8) (k := 9352)
      (b' := (s.sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 120#64)) (N := 9352) (n := 8) (k := 9344)
      (b' := (s.sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 128#64)) (N := 9344) (n := 8) (k := 9336)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 136#64)) (N := 9336) (n := 8) (k := 9328)
      (b' := (s.sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 144#64)) (N := 9328) (n := 8) (k := 9320)
      (b' := (s.sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 152#64)) (N := 9320) (n := 8) (k := 9312)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 160#64)) (N := 9312) (n := 4) (k := 9308)
      (b' := (s.sp + 164#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 164#64)) (N := 9308) (n := 4) (k := 9304)
      (b' := (s.sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 168#64)) (N := 9304) (n := 8) (k := 9296)
      (b' := (s.sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 176#64)) (N := 9296) (n := 8) (k := 9288)
      (b' := (s.sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 184#64)) (N := 9288) (n := 8) (k := 9280)
      (b' := (s.sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 192#64)) (N := 9280) (n := 64) (k := 9216)
      (b' := (s.sp + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 256#64)) (N := 9216) (n := 8) (k := 9208)
      (b' := (s.sp + 264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 264#64)) (N := 9208) (n := 8) (k := 9200)
      (b' := (s.sp + 272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 272#64)) (N := 9200) (n := 8) (k := 9192)
      (b' := (s.sp + 280#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 280#64)) (N := 9192) (n := 8) (k := 9184)
      (b' := (s.sp + 288#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 288#64)) (N := 9184) (n := 8) (k := 9176)
      (b' := (s.sp + 296#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 296#64)) (N := 9176) (n := 8) (k := 9168)
      (b' := (s.sp + 304#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 304#64)) (N := 9168) (n := 8) (k := 9160)
      (b' := (s.sp + 312#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 312#64)) (N := 9160) (n := 8) (k := 9152)
      (b' := (s.sp + 320#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 320#64)) (N := 9152) (n := 8128) (k := 1024)
      (b' := (s.sp + 8448#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 8448#64)) (N := 1024) (n := 512) (k := 512)
      (b' := (s.sp + 8960#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro u up ur ua us u19 u20 u24 u27 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (clearCount u d i z hms hz
    ((s.sp ↦₆₄ 0#64) ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 64#64) ↦₆₄ d.seed) ∗
       ((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 152#64) ↦₆₄ d.skp) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       ((s.sp + 256#64) ↦ₛ List.replicate 8192 0#8) ∗
       d.A ∗
       memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 36#64) 4 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       Tables ∗
       memRegion (s.sp + 8#64) 8 ∗
       memRegion (s.sp + 32#64) 4 ∗
       memRegion (s.sp + 48#64) 16 ∗
       memRegion (s.sp + 72#64) 40 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 164#64) 4 ∗
       memRegion (s.sp + 192#64) 64 ∗ F) target post up ur ua u19 u20 u24 u27 ?_)
  · rw [us];frame_perm
  intro v vp vr va vs v19 v20 v21 v24 v27 cv
  refine Harness.Sha2.Sched.pre_eq ?_ (ready v d i z f hz
    ((s.sp ↦₆₄ 0#64) ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 64#64) ↦₆₄ d.seed) ∗
       ((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 152#64) ↦₆₄ d.skp) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       ((s.sp + 256#64) ↦ₛ List.replicate 8192 0#8) ∗
       d.A ∗
       ((s.sp + 8448#64) ↦ₛ List.replicate 512 0#8) ∗
       ((s.sp + 8960#64) ↦ₛ List.replicate 512 0#8) ∗
       memRegion (s.sp + 8#64) 8 ∗
       memRegion (s.sp + 32#64) 4 ∗
       memRegion (s.sp + 48#64) 16 ∗
       memRegion (s.sp + 72#64) 40 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 164#64) 4 ∗
       memRegion (s.sp + 192#64) 64 ∗ F) target post vp vr va
    v19 v20 v21 v24 v27 ?_)
  · rw [vs,us];frame_perm
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans (vs.trans us)) rt (ct.trans (cv.trans cu)))
  rw [vs,us];frame_perm

end Harness.Sha2.FBatch32
