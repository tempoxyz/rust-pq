import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Chains
import Harness.Sha2.Sign32Lengths
import Harness.Sha2.Sign32Sibling
import Harness.Sha2.Kg32Specs
import Harness.Sha2.Xpk32Spec
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32 Harness.Sha2.Chunks
arm64_proof_prelude

def Bank (sp : BitVec 64) (pk sk : List (BitVec 8)) : SepProp :=
  ((sp + 256#64) ↦ₛ sk) ∗
       ((sp + 472#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((sp + 376#64) ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       RoX ∗
       Work sp

set_option maxRecDepth 24000 in
set_option maxHeartbeats 26000000 in
theorem signedRows (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (lo : Nat) (hmsg : msg.length = 32) (hsk : sk.length = 32)
    (hf : lo+1800 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223378#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 layer)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 kp)
    (next : ∀ (t : State) (off : Nat), lo ≤ off → off ≤ lo+1800 →
      t.pc = 0x2233d8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [20#5, 21#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 592#64) 24 ∗
       ((s.sp + 528#64) ↦ₛ msg) ∗
       ((s.sp + 616#64) ↦ₛ (chainSign pk sk msg layer tree kp)) ∗
       ((s.sp + 4904#64) ↦ₛ List.replicate 0 0#8) ∗
       memRegion (newPtr1 lo) (off-lo) ∗
       HeapAt off ∗
       Ad (s.sp + 560#64) layer tree 0#32 kp 0#32 0#32 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 616#64) 4288 ∗
       memRegion (s.sp + 592#64) 24 ∗
       ((s.sp + 528#64) ↦ₛ msg) ∗
       HeapAt lo ∗
       memRegion (s.sp + 560#64) 8 ∗
       memRegion (s.sp + 568#64) 4 ∗
       memRegion (s.sp + 572#64) 4 ∗
       memRegion (s.sp + 576#64) 4 ∗
       memRegion (s.sp + 580#64) 4 ∗
       memRegion (s.sp + 584#64) 4 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (lengths hmc s msg lo hmsg (by omega) layer kp tree
    (stackFrameAt (s.sp - BitVec.ofNat 64 224) (20480 - 224) ∗
       memRegion (s.sp + 616#64) 4288 ∗
       ((s.sp + 256#64) ↦ₛ sk) ∗
       ((s.sp + 472#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 376#64) ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       RoX ∗ F) target post hpc hrun hal x21 x27 x29 ?_)
  · rw [Bank,splitWork s.sp 224 (by decide)];frame_perm
  intro u c pos off pl po hi bound up ur ua us ku
  refine Harness.Sha2.Sched.pre_eq ?_ (signChains hms hmc u pk sk msg layer tree kp (newPtr1 pos) hmsg hsk
    (stackFrameAt (s.sp - BitVec.ofNat 64 5312) (20480 - 5312) ∗
       ((s.sp + 376#64) ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       ((s.sp + 528#64) ↦ₛ msg) ∗
       ((s.sp + 592#64) ↦₆₄ BitVec.ofNat 64 c) ∗
       memRegion (newPtr1 lo) (pos-lo) ∗
       memRegion (newPtr1 (pos+268)) (off-(pos+268)) ∗
       HeapAt off ∗ F) target post up ur ua
     ?_)
  · rw [us,sepConj_left_comm (Ad (s.sp + 560#64) layer tree 0#32 kp 0#32 0#32) (stackFrameAt (s.sp - BitVec.ofNat 64 224) (20480 - 224)),← sepConj_assoc (stackFrameAt s.sp 224),← splitWork s.sp 224 (by decide),splitWork s.sp 5312 (by decide)]
    simp only [RoX,RoW,skbFrame];frame_perm
  intro t tp tr ta ts kt
  refine SepWP.weaken_pre ?_ (next t off (by omega) (by omega) tp tr ta (ts.trans us)
    ((KeepRegsV.mono (by decide) ku).trans kt))
  rw [us]
  refine Mgf.ent1 (by sep_focus) (finishDigits s.sp msg hmsg lo c pos off pl po hi) ?_
  refine Entails.of_eq ?_
  rw [Bank,splitWork s.sp 5312 (by decide)]
  simp only [RoX,RoW,skbFrame];frame_perm

end Harness.Sha2.Sign32
