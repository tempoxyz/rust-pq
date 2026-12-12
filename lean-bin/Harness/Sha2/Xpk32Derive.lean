import Harness.Sha2.Xpk32Init
import Harness.Sha2.Xpk32Reconstruct
import Harness.Perm
import Harness.Sha2.Xpk32Start
import Harness.Sha2.Xpk32EnterOk
import Harness.Sha2.Xpk32PathInit
import Harness.Sha2.Xpk32Work
import Harness.Sha2.Xpk32Write
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32000 in
theorem walk (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (out seed sigp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (pk sig msg : List (BitVec 8)) (hp : Nat) (hs : 2144+32*hp ≤ sig.length) (hl : sig.length < 2^32) (hp0 : 0 < hp) (hp20 : hp < 2^20)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227610#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x227974#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Result t (root pk layer tree kp sig msg hp) →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 36#64) 4 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 192#64) 4 ∗
       ((s.sp + 276#64) ↦₃₂ layer) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       memRegion (s.sp + 336#64) 128 ∗
       memRegion (s.sp + 4624#64) 64 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       memRegion s.sp 16 ∗
       memRegion (s.sp + 32#64) 4 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 196#64) 12 ∗
       memRegion (s.sp + 272#64) 4 ∗
       memRegion (s.sp + 280#64) 56 ∗
       memRegion (s.sp + 464#64) 4160 ∗
       (sigp ↦ₛ sig) ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Live s.sp out seed sigp sig.length hp layer tree kp (node pk layer tree kp sig msg) ∗
       (sigp ↦ₛ sig) ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗ F) post := by
  have hn := node_length pk layer tree kp sig msg
  refine Harness.Sha2.Sched.pre_eq ?_ (setup_path s sigp kp sig (node pk layer tree kp sig msg) hn hp hs hl hp0 hp20
    (memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       memRegion (s.sp + 32#64) 72 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 140#64) 68 ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       memRegion (s.sp + 272#64) 4 ∗
       ((s.sp + 276#64) ↦₃₂ layer) ∗
       memRegion (s.sp + 312#64) 4376 ∗ (sigp ↦ₛ sig) ∗ (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗ F) target post hpc hrun hal  ?_)
  · rw [Live]; frame_perm
  intro t tp tr ta ts tv hdr
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.weaken_pre (sepConj_mono_left
    (Q := (sigp ↦ₛ sig) ∗ (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗ F) (release_first s.sp out seed sigp sig.length hp layer tree kp (node pk layer tree kp sig msg) hn)) ?_)
  · rw [Live];frame_perm
  rw [work_open,workRest]
  obtain _ | rr := hp
  · omega
  refine Harness.Sha2.Sched.pre_eq ?_ (path_loop hmc hms seed tree sigp layer pk sig hl rr t 0 kp.toNat
    (node pk layer tree kp sig msg) (((s.sp + 16#64) ↦₆₄ out) ∗
       memRegion s.sp 16 ∗
       memRegion (s.sp + 32#64) 4 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 196#64) 12 ∗
       memRegion (s.sp + 272#64) 4 ∗
       memRegion (s.sp + 280#64) 56 ∗
       memRegion (s.sp + 464#64) 4160 ∗ F) target post (by omega) (by omega) kp.isLt tp tr ta hdr ?_)
  · rw [ts];frame_perm
  intro u upc ur ua us uv du
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next u upc ur ua us (uv.trans tv) du)
  frame_perm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32000 in
theorem derive (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (out seed sigp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (pk sig msg : List (BitVec 8)) (hp : Nat) (hs : 2144+32*hp ≤ sig.length) (hl : sig.length < 2^32) (hp0 : 0 < hp) (hp20 : hp < 2^20)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227610#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x227a78#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion s.sp 4688 ∗
       (out ↦ₛ (root pk layer tree kp sig msg hp)) ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Live s.sp out seed sigp sig.length hp layer tree kp (node pk layer tree kp sig msg) ∗
       memRegion out 32 ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗ F) post := by
  have split : stackFrameAt s.sp skbFrame = stackFrameAt s.sp 1376 ∗ stackFrameAt (s.sp - 1376#64) 3936 := stackFrameAt_split s.sp 1376 3936
  refine Harness.Sha2.Sched.pre_eq ?_ (walk hmc hms s out seed sigp layer tree kp pk sig msg hp hs hl hp0 hp20
    (memRegion out 32 ∗
       stackFrameAt (s.sp - 1376#64) 3936 ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗ F) target post hpc hrun hal  ?_)
  · rw [split];frame_perm
  intro t tp tr ta ts tv result
  refine Harness.Sha2.Sched.pre_eq ?_ (write_result t out (root pk layer tree kp sig msg hp)
    (memRegion (s.sp + 36#64) 4 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 192#64) 4 ∗
       ((s.sp + 276#64) ↦₃₂ layer) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       memRegion (s.sp + 336#64) 128 ∗
       memRegion (s.sp + 4624#64) 64 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗
       (sigp ↦ₛ sig) ∗
       memRegion s.sp 16 ∗
       memRegion (s.sp + 32#64) 4 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 196#64) 12 ∗
       memRegion (s.sp + 272#64) 4 ∗
       memRegion (s.sp + 280#64) 56 ∗
       memRegion (s.sp + 464#64) 4160 ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt (s.sp - 1376#64) 3936 ∗ F) target post tp tr ta result ?_)
  · rw [ts];frame_perm
  intro u upc ur ua us uv
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.weaken_pre (sepConj_mono_left
    (Q := (out ↦ₛ (root pk layer tree kp sig msg hp)) ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗ F)
    (release_last s.sp out seed sigp sig.length hp layer tree kp)) ?_)
  · rw [work_open,workRest,split];frame_perm
  exact next u upc ur ua us (uv.trans tv)

end Harness.Sha2.Xpk32
