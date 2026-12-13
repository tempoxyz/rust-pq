import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16Index
import Harness.Sha2.FBatch16Copy
import Harness.Sha2.FBatch16Pad
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
import Harness.Sha2.SkBlocks16Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Sha2.SkBlocks16
arm64_proof_prelude

set_option maxHeartbeats 18000000 in
theorem makeBlock (s : State) (d : Info) (hmc : MemcpyOk) (hms : MemsetOk) (a m j : Nat)
    (g : Valid d 16) (hm : m ≤ 128) (hj : j < m) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21b114#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Index s d a m j)
    (next : ∀ t : State, t.pc = (if j+1 = m then 0x21b218#64 else 0x21b108#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d a m (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shifts s.sp d ∗
       Stride s.sp m ∗
       ((s.sp + 8432#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ BitVec.ofNat 32 (a+j+0)) ∗
       ((s.sp + 8944#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ BitVec.ofNat 32 (a+j+1)) ∗
       (d.skp ↦ₛ d.sk) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ raw d (a+j)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Shifts s.sp d ∗
       Stride s.sp m ∗
       ((s.sp + 8432#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ 0#32) ∗
       ((s.sp + 8944#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ 0#32) ∗
       (d.skp ↦ₛ d.sk) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ List.replicate 64 0#8) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (copy s d hmc a m j g
    (Stride s.sp m ∗
       ((s.sp + 8432#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ 0#32) ∗
       ((s.sp + 8944#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ 0#32) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 38#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 39#64) ↦ₛ List.replicate 23 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 63#64) ↦₈ 0#8) ∗ F) target post hpc hrun hal r ?_)
  · rw [rep64_split,blk_split _ _ _ _ rfl (by simp) (by simp),
      show List.replicate 22 0#8 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] from rfl]
    frame_perm
  intro u up ur ua us ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (padLane u d hms a m j hm hj lim
    (Shifts s.sp d ∗
       (d.skp ↦ₛ d.sk) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ (d.addr 6#32 0 (a+j)).compress) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 22#64) ↦ₛ d.sk) ∗ F) target post up ur ua ru ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu))
  unfold raw shortBlk
  rw [us,blk_split _ _ _ _ (adrs_compress_length _) g.sk (by simp)]
  frame_perm

set_option maxHeartbeats 18000000 in
theorem one (s : State) (d : Info) (hmc : MemcpyOk) (hms : MemsetOk) (a m j : Nat)
    (g : Valid d 16) (hm : m ≤ 128) (hj : j < m) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21b108#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Regs s d a m j)
    (next : ∀ t : State, t.pc = (if j+1 = m then 0x21b218#64 else 0x21b108#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d a m (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shifts s.sp d ∗
       Stride s.sp m ∗
       ((s.sp + 8432#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ BitVec.ofNat 32 (a+j+0)) ∗
       ((s.sp + 8944#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ BitVec.ofNat 32 (a+j+1)) ∗
       (d.skp ↦ₛ d.sk) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ raw d (a+j)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Shifts s.sp d ∗
       Stride s.sp m ∗
       ((s.sp + 8432#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ 0#32) ∗
       ((s.sp + 8944#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ 0#32) ∗
       (d.skp ↦ₛ d.sk) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦ₛ List.replicate 64 0#8) ∗ F) post := by
  refine index s d a m j hj lim _ target post hpc hrun hal r ?_
  intro u up ur ua us ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (makeBlock u d hmc hms a m j g hm hj lim F target post up ur ua ru ?_)
  · rw [us]
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu))
  rw [us]

end Harness.Sha2.FBatch16
