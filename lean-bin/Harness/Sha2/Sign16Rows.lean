import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Chains
import Harness.Sha2.Sign16Lengths
import Harness.Sha2.Sign16Sibling
import Harness.Sha2.Kg16Specs
import Harness.Sha2.Xpk16Spec
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16 Harness.Sha2.Chunks
arm64_proof_prelude

def Bank (sp : BitVec 64) (pk sk : List (BitVec 8)) : SepProp :=
  ((sp + 296#64) ↦ₛ sk) ∗
       ((sp + 448#64) ↦ₛ enc32 (seedSt pk)) ∗
       RoX ∗
       ((sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((sp + 112#64) ↦₆₄ 0x3830282018100800#64) ∗
       ((sp + 120#64) ↦₆₄ 0xffffffffffffffff#64) ∗
       ((sp + 128#64) ↦₆₄ 0x0#64) ∗
       ((sp + 136#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
       ((sp + 144#64) ↦₆₄ 0xfffffffffffffff0#64) ∗
       ((sp + 152#64) ↦₆₄ 0xffffffffffffffe8#64) ∗
       ((sp + 160#64) ↦₆₄ 0xffffffffffffffe0#64) ∗
       ((sp + 168#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
       ((sp + 176#64) ↦₆₄ 0xffffffffffffffd0#64) ∗
       ((sp + 184#64) ↦₆₄ 0xffffffffffffffc8#64) ∗
       Work sp

set_option maxRecDepth 24000 in
set_option maxHeartbeats 26000000 in
theorem signedRows (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (lo : Nat) (hmsg : msg.length = 16) (hsk : sk.length = 16)
    (hf : lo+1800 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2145d8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 4848#64))
    (x24 : s.readReg64 (.gpr 24#5) = (s.sp + 4848#64))
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 layer)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 kp)
    (next : ∀ (t : State) (off : Nat), lo ≤ off → off ≤ lo+1800 →
      t.pc = 0x214c4c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 24#5, 26#5, 27#5] s t →
      SepWP Harness.Text.textProg target t
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 536#64) 24 ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       ((s.sp + 560#64) ↦ₛ (chainSign pk sk msg layer tree kp)) ∗
       ((s.sp + 2800#64) ↦ₛ List.replicate 2048 0#8) ∗
       memRegion (newPtr1 lo) (off-lo) ∗
       HeapAt off ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 4848#64) 4288 ∗
       ((s.sp + 216#64) ↦₆₄ tree) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 560#64) 4288 ∗
       memRegion (s.sp + 536#64) 24 ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       HeapAt lo ∗
       memRegion (s.sp + 4848#64) 4288 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (lengths hmc s msg lo hmsg (by omega)
    (stackFrameAt (s.sp - BitVec.ofNat 64 224) (20480 - 224) ∗
       memRegion (s.sp + 560#64) 4288 ∗
       ((s.sp + 296#64) ↦ₛ sk) ∗
       ((s.sp + 448#64) ↦ₛ enc32 (seedSt pk)) ∗
       RoX ∗
       ((s.sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 112#64) ↦₆₄ 0x3830282018100800#64) ∗
       ((s.sp + 120#64) ↦₆₄ 0xffffffffffffffff#64) ∗
       ((s.sp + 128#64) ↦₆₄ 0x0#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
       ((s.sp + 144#64) ↦₆₄ 0xfffffffffffffff0#64) ∗
       ((s.sp + 152#64) ↦₆₄ 0xffffffffffffffe8#64) ∗
       ((s.sp + 160#64) ↦₆₄ 0xffffffffffffffe0#64) ∗
       ((s.sp + 168#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
       ((s.sp + 176#64) ↦₆₄ 0xffffffffffffffd0#64) ∗
       ((s.sp + 184#64) ↦₆₄ 0xffffffffffffffc8#64) ∗
       memRegion (s.sp + 4848#64) 4288 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗ F) target post hpc hrun hal  ?_)
  · rw [Bank,splitWork s.sp 224 (by decide)];frame_perm
  intro u c pos off pl po hi bound up ur ua us ku
  refine Harness.Sha2.Sched.pre_eq ?_ (signChains hms hmc u pk sk msg layer tree kp (newPtr1 pos) hmsg hsk
    (stackFrameAt (s.sp - BitVec.ofNat 64 816) (20480 - 816) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       TreeTyp ∗
       PairLen ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       ((s.sp + 536#64) ↦₆₄ BitVec.ofNat 64 c) ∗
       memRegion (newPtr1 lo) (pos-lo) ∗
       memRegion (newPtr1 (pos+140)) (off-(pos+140)) ∗
       HeapAt off ∗ F) target post up ur ua
    (by rw [us];exact ((ku.1 19#5 (by decide)).trans x19)) (by rw [us];exact ((ku.1 24#5 (by decide)).trans x24)) ((ku.1 21#5 (by decide)).trans x21) ((ku.1 26#5 (by decide)).trans x26) ((ku.1 27#5 (by decide)).trans x27) ?_)
  · rw [us,← sepConj_assoc (stackFrameAt s.sp 224),← splitWork s.sp 224 (by decide),splitWork s.sp 816 (by decide)]
    simp only [RoX,RoW];frame_perm
  intro t tp tr ta ts kt
  refine SepWP.weaken_pre ?_ (next t off (by omega) (by omega) tp tr ta (ts.trans us)
    ((KeepRegsV.mono (by decide) ku).trans kt))
  rw [us]
  refine Mgf.ent1 (by sep_focus) (finishDigits s.sp msg hmsg lo c pos off pl po hi) ?_
  refine Entails.of_eq ?_
  rw [Bank,splitWork s.sp 816 (by decide)]
  simp only [RoX,RoW];frame_perm

end Harness.Sha2.Sign16
