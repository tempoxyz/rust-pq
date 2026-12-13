import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32ToDigit
import Harness.Sha2.Kg32Specs
import Harness.Sha2.Xpk32Spec
import Harness.Sha2.Wots32Ok
import Harness.Sha2.SkBlocks32Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32 Harness.Sha2.Chunks
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem keyBlocks (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hsk : sk.length = 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22339c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x2233b0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [20#5, 21#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 616#64) ↦ₛ (skRes (seedSt pk) layer tree 0#32 kp sk ++ List.replicate 0 0#8)) ∗
       ((s.sp + 256#64) ↦ₛ sk) ∗
       ((s.sp + 472#64) ↦ₛ enc32 (seedSt pk)) ∗
       Ad (s.sp + 560#64) layer tree 0#32 kp 0#32 0#32 ∗
       KTab ∗
       Tables ∗
       Zeros ∗
       Ones ∗
       stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 616#64) 4288 ∗
       ((s.sp + 256#64) ↦ₛ sk) ∗
       ((s.sp + 472#64) ↦ₛ enc32 (seedSt pk)) ∗
       Ad (s.sp + 560#64) layer tree 0#32 kp 0#32 0#32 ∗
       KTab ∗
       Tables ∗
       Zeros ∗
       Ones ∗
       stackFrameAt s.sp skbFrame ∗ F) post := by
  have hcode := sign32_hasCode
  wp_sym_steps 5
  refine Harness.Sha2.Sched.pre_eq ?_ (Wots32.call_skbW (SkBlocks32.skb_ok hms hmc (Chain32.chain_ok hms hmc)) _
    (s.sp + 616#64) (s.sp + 256#64) (s.sp + 376#64) (s.sp + 560#64) s.sp sk (seedSt pk)
    layer tree 0#32 kp 0#32 0#32 hsk (seedSt_length _) (by simp only [wp_norm]) F
    0x2233b0#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Wots32.AdW,Wots32.TabD,BitVec.add_assoc,BitVec.reduceAdd]
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by rw [ts];simp [wp_norm]) ?_)
  · simp only [Wots32.AdW,Wots32.TabD,BitVec.add_assoc,BitVec.reduceAdd]
  have h := KeepRegsV.mono (rs' := [20#5, 21#5, 23#5, 24#5, 27#5, 28#5, 29#5]) (by decide) (Signing.saved ct)
  refine ⟨fun r m => ?_,trivial,?_⟩
  · rw [h.1 r m]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · rw [h.2.2];simp [wp_norm]

set_option maxRecDepth 28000 in
set_option maxHeartbeats 32000000 in
theorem signChains (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (dp : BitVec 64) (hmsg : msg.length = 32) (hsk : sk.length = 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22339c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)

    (next : ∀ t : State, t.pc = 0x2233d8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [20#5, 21#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 616#64) ↦ₛ (chainSign pk sk msg layer tree kp)) ∗
       ((s.sp + 4904#64) ↦ₛ List.replicate 0 0#8) ∗
       ((s.sp + 256#64) ↦ₛ sk) ∗
       ((s.sp + 472#64) ↦ₛ enc32 (seedSt pk)) ∗
       Ad (s.sp + 560#64) layer tree 0#32 kp 0#32 0#32 ∗
       KTab ∗
       Tables ∗
       Zeros ∗
       Ones ∗
       stackFrameAt s.sp skbFrame ∗
       (dp ↦ₛ Shake.WDig.enc (Shake.WDig32.wdig msg)) ∗
       ((s.sp + 600#64) ↦₆₄ dp) ∗
       ((s.sp + 608#64) ↦₆₄ 67#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 616#64) 4288 ∗
       ((s.sp + 256#64) ↦ₛ sk) ∗
       ((s.sp + 472#64) ↦ₛ enc32 (seedSt pk)) ∗
       Ad (s.sp + 560#64) layer tree 0#32 kp 0#32 0#32 ∗
       KTab ∗
       Tables ∗
       Zeros ∗
       Ones ∗
       stackFrameAt s.sp skbFrame ∗
       (dp ↦ₛ Shake.WDig.enc (Shake.WDig32.wdig msg)) ∗
       ((s.sp + 600#64) ↦₆₄ dp) ∗
       ((s.sp + 608#64) ↦₆₄ 67#64) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (keyBlocks hms hmc s pk sk layer tree kp hsk
    ((dp ↦ₛ Shake.WDig.enc (Shake.WDig32.wdig msg)) ∗ ((s.sp + 600#64) ↦₆₄ dp) ∗
       ((s.sp + 608#64) ↦₆₄ 67#64) ∗ F) target post hpc hrun hal ?_)
  · frame_perm
  intro u up ur ua us ku
  refine Harness.Sha2.Sched.pre_eq ?_ (chainToDigit hms hmc u pk sk msg layer tree kp dp hmsg
    (((s.sp + 256#64) ↦ₛ sk) ∗
       Tables ∗
       Ad (s.sp + 560#64) layer tree 0#32 kp 0#32 0#32 ∗
       Ones ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 800) (5312 - 800) ∗ F) target post up ur ua ?_)
  · rw [us,Wots32.skb_split800];frame_perm
  intro t tp tr ta ts kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) (ku.trans kt))
  rw [us,Wots32.skb_split800];frame_perm

end Harness.Sha2.Sign32
