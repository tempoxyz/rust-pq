import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16ToDigit
import Harness.Sha2.Sign16Prehash
import Harness.Sha2.Sign16Stock
import Harness.Sha2.Kg16Specs
import Harness.Sha2.Xpk16Spec
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16 Harness.Sha2.Chunks
arm64_proof_prelude

set_option maxRecDepth 28000 in
set_option maxHeartbeats 32000000 in
theorem signChains (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (dp : BitVec 64) (hmsg : msg.length = 16) (hsk : sk.length = 16) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2145e4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 4848#64))
    (x24 : s.readReg64 (.gpr 24#5) = (s.sp + 4848#64))
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 layer)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 kp)
    (next : ∀ t : State, t.pc = 0x214c4c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 24#5, 26#5, 27#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 560#64) ↦ₛ (chainSign pk sk msg layer tree kp)) ∗
       ((s.sp + 2800#64) ↦ₛ List.replicate 2048 0#8) ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       ((s.sp + 216#64) ↦₆₄ tree) ∗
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
       ((s.sp + 296#64) ↦ₛ sk) ∗
       memRegion (s.sp + 4848#64) 4288 ∗
       ((s.sp + 448#64) ↦ₛ enc32 (seedSt pk)) ∗
       Zeros ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       (dp ↦ₛ Shake.WDig.enc (Shake.WDig16.wdig msg)) ∗
       ((s.sp + 544#64) ↦₆₄ dp) ∗
       ((s.sp + 552#64) ↦₆₄ 35#64) ∗
       Ones ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 4848#64) 4288 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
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
       ((s.sp + 296#64) ↦ₛ sk) ∗
       memRegion (s.sp + 560#64) 4288 ∗
       ((s.sp + 448#64) ↦ₛ enc32 (seedSt pk)) ∗
       Zeros ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       (dp ↦ₛ Shake.WDig.enc (Shake.WDig16.wdig msg)) ∗
       ((s.sp + 544#64) ↦₆₄ dp) ∗
       ((s.sp + 552#64) ↦₆₄ 35#64) ∗
       Ones ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (populate hms hmc s layer kp tree sk hsk
    (((s.sp + 448#64) ↦ₛ enc32 (seedSt pk)) ∗
       Zeros ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       (dp ↦ₛ Shake.WDig.enc (Shake.WDig16.wdig msg)) ∗
       ((s.sp + 544#64) ↦₆₄ dp) ∗
       ((s.sp + 552#64) ↦₆₄ 35#64) ∗
       Ones ∗ memRegion (s.sp + 560#64) 4288 ∗ F) target post hpc hrun hal x19 x24 x21 x26 x27 ?_)
  · frame_perm
  intro u up ur ua us ku
  refine Harness.Sha2.Sched.pre_eq ?_ (hashOnce hms hmc u pk sk layer tree kp hsk
    (((s.sp + 7088#64) ↦ₛ List.replicate 2048 0#8) ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       ((s.sp + 216#64) ↦₆₄ tree) ∗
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
       ((s.sp + 296#64) ↦ₛ sk) ∗
       memRegion (s.sp + 560#64) 4288 ∗
       (dp ↦ₛ Shake.WDig.enc (Shake.WDig16.wdig msg)) ∗
       ((s.sp + 544#64) ↦₆₄ dp) ∗
       ((s.sp + 552#64) ↦₆₄ 35#64) ∗ F) target post up ur ua ?_)
  · rw [us];frame_perm
  intro v vp vr va vs v20 v21 kv
  rw [us] at vs v20 ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (clearDomain hmc v pk sk layer tree kp hsk
    (memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       ((s.sp + 216#64) ↦₆₄ tree) ∗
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
       ((s.sp + 296#64) ↦ₛ sk) ∗
       ((s.sp + 448#64) ↦ₛ enc32 (seedSt pk)) ∗
       Zeros ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       (dp ↦ₛ Shake.WDig.enc (Shake.WDig16.wdig msg)) ∗
       ((s.sp + 544#64) ↦₆₄ dp) ∗
       ((s.sp + 552#64) ↦₆₄ 35#64) ∗
       Ones ∗ F) target post vp vr va (by rw [vs];exact v20) v21 ?_)
  · rw [vs];frame_perm
  intro z zp zr za zs z19 z20 z21 kz
  rw [vs] at zs z20 z19 ⊢
  have h : KeepRegsV [19#5, 24#5, 26#5, 27#5] s z := by
    have k := ku.trans (kv.trans kz)
    refine ⟨fun r h => ?_,trivial,k.2.2⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact z19.trans x19.symm
    all_goals exact k.1 _ (by decide)
  refine Harness.Sha2.Sched.pre_eq ?_ (chainToDigit hms hmc z pk sk msg layer tree kp dp hmsg
    (((s.sp + 4848#64) ↦ₛ (skRes (seedSt pk) layer tree 0#32 kp sk ++ List.replicate 2048 0#8)) ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       ((s.sp + 216#64) ↦₆₄ tree) ∗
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
       ((s.sp + 296#64) ↦ₛ sk) ∗
       Ones ∗ F) target post zp zr za (by rw [zs];exact z20) z21 ?_)
  · rw [zs];frame_perm
  intro t tp tr ta ts kt
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans zs) (h.trans kt))
  rw [zs]
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length
    (a := (s.sp + 4848#64)) (show (skRes (seedSt pk) layer tree 0#32 kp sk ++ List.replicate 2048 0#8).length = 4288 by rw [List.length_append,skRes_length,List.length_replicate])) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Sign16
