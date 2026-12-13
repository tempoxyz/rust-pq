import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Copy
import Harness.Sha2.Fpk24Pad
import Harness.Sha2.Fpk24Index
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
import Harness.Sha2.SkBlocks24Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.ThashVals16 Harness.Sha2.SkBlocks24
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem makeBlock (s : State) (d : Args) (hmc : MemcpyOk) (hms : MemsetOk) (i : Nat)
    (g : Good d 24) (hi : i < d.k)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e928#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Index s d i)
    (next : ∀ t : State, t.pc = (if i+1 = d.k then 0x21ea38#64 else 0x21e900#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d (i+1) →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shifts s.sp d ∗
       Stride s.sp d ∗
       ((s.sp + 2480#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (d.index i+0)) ∗
       ((s.sp + 2620#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (d.index i+1)) ∗
       ((d.sigp + BitVec.ofNat 64 (d.start 24 i)) ↦ₛ d.sk 24 i) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) ↦ₛ raw d i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Shifts s.sp d ∗
       Stride s.sp d ∗
       ((s.sp + 2480#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ 0#32) ∗
       ((s.sp + 2620#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ 0#32) ∗
       ((d.sigp + BitVec.ofNat 64 (d.start 24 i)) ↦ₛ d.sk 24 i) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) ↦ₛ List.replicate 64 0#8) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (copy s d hmc i g hi (Stride s.sp d ∗
       ((s.sp + 2480#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ 0#32) ∗
       ((s.sp + 2620#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ 0#32) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 46#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 47#64) ↦ₛ List.replicate 15 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 63#64) ↦₈ 0#8) ∗
       F)
    target post hpc hrun hal r ?_)
  · rw [rep64_split,blk_split _ _ _ _ rfl (by simp) (by simp),
      show List.replicate 22 0#8 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] from rfl]
    frame_perm
  intro u up ur ua us ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (padLane u d hms i g hi
    (Shifts s.sp d ∗
       ((d.sigp + BitVec.ofNat 64 (d.start 24 i)) ↦ₛ d.sk 24 i) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) ↦ₛ (d.address i).compress) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 22#64) ↦ₛ d.sk 24 i) ∗
       F)
    target post up ur ua ru ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu))
  unfold raw shortBlk
  rw [us,blk_split _ _ _ _ (adrs_compress_length _) (g.sk_length hi) (by simp)]
  frame_perm

set_option maxHeartbeats 16000000 in
theorem one (s : State) (d : Args) (hmc : MemcpyOk) (hms : MemsetOk) (dp : BitVec 64) (i : Nat)
    (g : Good d 24) (hi : i < d.k)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e900#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Regs s d i)
    (next : ∀ t : State, t.pc = (if i+1 = d.k then 0x21ea38#64 else 0x21e900#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d (i+1) →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shifts s.sp d ∗
       Stride s.sp d ∗
       IndexMem s.sp d dp ∗
       ((s.sp + 2480#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (d.index i+0)) ∗
       ((s.sp + 2620#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (d.index i+1)) ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) ↦ₛ raw d i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Shifts s.sp d ∗
       Stride s.sp d ∗
       IndexMem s.sp d dp ∗
       ((s.sp + 2480#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ 0#32) ∗
       ((s.sp + 2620#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ 0#32) ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) ↦ₛ List.replicate 64 0#8) ∗ F) post := by
  have h := g.range hi
  have e := pointsToBytes_focus d.sigp d.sig (d.start 24 i) 24 (by omega)
  rw [show ProofLib.ByteSlice.slice d.sig (d.start 24 i) 24 = d.sk 24 i from rfl] at e
  refine Mgf.pf (by sep_focus) (index s d dp i g hi _ target post hpc hrun hal r ?_)
  intro u up ur ua us ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (makeBlock u d hmc hms i g hi
    (IndexMem s.sp d dp ∗
       (d.sigp ↦ₛ d.sig.take (d.start 24 i)) ∗
       ((d.sigp + BitVec.ofNat 64 (d.start 24 i + 24)) ↦ₛ d.sig.drop (d.start 24 i + 24)) ∗
       F)
    target post up ur ua ru ?_)
  · rw [us,e];frame_perm
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu))
  rw [us,e];frame_perm

end Harness.Sha2.Fpk24
