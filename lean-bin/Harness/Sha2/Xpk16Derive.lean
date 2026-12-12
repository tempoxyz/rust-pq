import Harness.Sha2.Xpk16Init
import Harness.Sha2.Xpk16Reconstruct
import Harness.Perm
import Harness.Sha2.Xpk16Start
import Harness.Sha2.Xpk16EnterOk
import Harness.Sha2.Xpk16Walk
import Harness.Sha2.SkBlocks16Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

theorem copy_root (hmc : MemcpyOk) (s : State) (out : BitVec 64)
    (root : List (BitVec 8)) (len : root.length = 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219084#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x219094#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 32#64) ↦₆₄ out) ∗
       ((s.sp + 168#64) ↦ₛ root) ∗
       (out ↦ₛ root) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 16 ∗
       ((s.sp + 168#64) ↦ₛ root) ∗
       ((s.sp + 32#64) ↦₆₄ out) ∗ F) post := by
  have hcode := xpk16_hasCode
  wp_sym_steps 4
  refine SkBlocks16.call_memcpy16 hmc _ out (s.sp + 168#64) root len _ 0x219094#64
    target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts cs _
  have hv := (KeepRegsV.of_calleeSaved (rs := []) (by simp) cs).2.2
  simp only [wp_norm] at ts hv
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts hv)
  frame_perm

theorem derive (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (out seed sigp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (pk sig msg : List (BitVec 8)) (hp : Nat) (hs : 560+16*hp ≤ sig.length) (hl : sig.length < 2^32) (hp0 : 0 < hp) (hp20 : hp < 2^20)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218f40#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 kp)
    (x27 : s.readReg64 (.gpr 27#5) = seed)
    (next : ∀ t : State, t.pc = 0x219094#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion s.sp 4528 ∗
       (out ↦ₛ (root pk layer tree kp sig msg hp)) ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       TreeTyp ∗ PairLen ∗
       stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Live s.sp out seed sigp sig.length hp layer tree kp (node pk layer tree kp sig msg) ∗
       memRegion out 16 ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       TreeTyp ∗ PairLen ∗
       stackFrameAt s.sp skbFrame ∗ F) post := by
  have split : stackFrameAt s.sp skbFrame = stackFrameAt s.sp 416 ∗ stackFrameAt (s.sp - 416#64) 4896 := stackFrameAt_split s.sp 416 4896
  refine Harness.Sha2.Sched.pre_eq ?_ (walk hms s out seed sigp layer tree kp pk sig msg hp hs hl hp0 hp20
    (memRegion out 16 ∗ Tables ∗ ThashVals16.Tab2 ∗ stackFrameAt (s.sp - 416#64) 4896 ∗ F)
    target post hpc hrun hal x21 x22 x27 ?_)
  · rw [split];frame_perm
  intro t tp tr ta ts tv
  refine Harness.Sha2.Sched.pre_eq ?_ (copy_root hmc t out (root pk layer tree kp sig msg hp) (root_len ..)
    (memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
       ((s.sp + 24#64) ↦₆₄ sigp) ∗
       memRegion (s.sp + 40#64) 4 ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
       memRegion (s.sp + 48#64) 116 ∗
       ((s.sp + 164#64) ↦₃₂ layer) ∗
       memRegion (s.sp + 184#64) 4344 ∗ (sigp ↦ₛ sig) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       TreeTyp ∗ PairLen ∗
       stackFrameAt s.sp skbFrame ∗ F)
    target post tp tr ta ?_)
  · rw [ts,Live,split];frame_perm
  intro u upc ur ua us uv
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.weaken_pre (sepConj_mono_left
    (Q := (out ↦ₛ (root pk layer tree kp sig msg hp)) ∗ (sigp ↦ₛ sig) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       TreeTyp ∗ PairLen ∗
       stackFrameAt s.sp skbFrame ∗ F)
    (release s.sp out seed sigp sig.length hp layer tree kp (root pk layer tree kp sig msg hp) (root_len ..))) ?_)
  · rw [Live];frame_perm
  exact next u upc ur ua us (uv.trans tv)

end Harness.Sha2.Xpk16
