import Harness.Sha2.Xpk24Calls
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Chunks KeccakBin.Round
arm64_proof_prelude

/-- Apply the per-signature WOTS+ digits, read from writable allocation, not a table. -/
theorem chains (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (seed dp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (pk sig msg : List (BitVec 8)) (hs : 1224 ≤ sig.length) (hm : msg.length = 24) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220538#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 kp)
    (x22 : s.readReg64 (.gpr 22#5) = tree)
    (next : ∀ t : State, t.pc = 0x22055c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 (.gpr 19#5) = seed →
      t.readReg64 (.gpr 29#5) = BitVec.setWidth 64 kp →
      t.readReg64 (.gpr 22#5) = tree →
      SepWP Harness.Text.textProg target t
      (((s.sp + 288#64) ↦₆₄ dp) ∗
       ((s.sp + 296#64) ↦₆₄ 51#64) ∗
       ((s.sp + 32#64) ↦₆₄ seed) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 304#64) ↦ₛ pkBlocks pk layer tree kp sig msg) ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       KTab ∗
       stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 288#64) ↦₆₄ dp) ∗
       ((s.sp + 296#64) ↦₆₄ 51#64) ∗
       ((s.sp + 32#64) ↦₆₄ seed) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 304#64) ↦ₛ sigBlocks layer tree kp sig 51) ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       KTab ∗
       stackFrameAt s.sp skbFrame ∗ F) post := by
  refine to_chain s seed dp tree kp _ target post hpc hrun hal x29 x22  ?_
  intro t tp tr ta ts tv tl t0 t1 t2 t3 t4 t5 t6 t19 t29 t22
  have hd : (digits msg).length = 51 := Harness.Shake.Xpk24.wdig_length msg hm
  refine Harness.Sha2.Sched.pre_eq ?_ (run_chains (Chain24.chain_with false true hms hmc)
    t (seed + 64#64) (s.sp + 304#64) dp (digits msg) hd (seedSt pk) (sigBlocks layer tree kp sig 51)
    (seedSt_length pk) (blocks_len layer tree kp sig hs 51 (by decide))
    (((s.sp + 288#64) ↦₆₄ dp) ∗
       ((s.sp + 296#64) ↦₆₄ 51#64) ∗
       ((s.sp + 32#64) ↦₆₄ seed) ∗ F) 0x22055c#64 target post tp tr ta tl t0 t1 t2 t3 t4 t5 t6 ?_)
  · rw [ts]; frame_perm
  intro u up ur ua us cs
  have uv := (KeepRegsV.of_calleeSaved (rs := []) (by simp) cs).2.2
  obtain ⟨c19, _, _, c22, _, _, _, _, _, _, c29, _⟩ := cs
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next u up ur ua us (uv.trans tv) (c19.trans t19) (c29.trans t29) (c22.trans t22))
  unfold pkBlocks
  frame_perm

/-- Endpoint blocks are hashed with a WOTS_PK address whose last two words are clear. -/
theorem hash_pk (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (seed : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (pk sig msg : List (BitVec 8)) (hs : 1224 ≤ sig.length) (hm : msg.length = 24) (z0 : BitVec 32) (z1 : BitVec 64) (z2 z3 z4 z5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22055c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = seed)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 kp)
    (x22 : s.readReg64 (.gpr 22#5) = tree)
    (next : ∀ t : State, t.pc = 0x220594#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 (.gpr 29#5) = BitVec.setWidth 64 kp →
      SepWP Harness.Text.textProg target t
      (((s.sp + 252#64) ↦₃₂ layer) ∗
       Ad (s.sp + 4592#64) layer tree 1#32 kp 0#32 0#32 ∗
       ((s.sp + 256#64) ↦ₛ node pk layer tree kp sig msg) ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       ((s.sp + 304#64) ↦ₛ pkBlocks pk layer tree kp sig msg) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 252#64) ↦₃₂ layer) ∗
       Ad (s.sp + 4592#64) z0 z1 z2 z3 z4 z5 ∗
       memRegion (s.sp + 256#64) 24 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       ((s.sp + 304#64) ↦ₛ pkBlocks pk layer tree kp sig msg) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗ F) post := by
  refine to_hash s seed layer tree kp z0 z1 z2 z3 z4 z5 _ target post
    hpc hrun hal x19 x29 x22 ?_
  intro t tp tr ta ts tv tl t0 t1 t2 t3 t29
  refine Harness.Sha2.Sched.pre_eq ?_ (Wots24.call_tv (ThashVals24.thash_vals_ok hms hmc) t (s.sp + 256#64) seed (s.sp + 4592#64) (s.sp + 304#64)
    (seedSt512 pk) layer tree 1#32 kp 0#32 0#32 (pkBlocks pk layer tree kp sig msg)
    (seedSt512_length pk) (pkBlocks_length pk layer tree kp sig msg hs hm)
    (((s.sp + 252#64) ↦₃₂ layer) ∗ F) 0x220594#64 target post tp tr ta tl t0 t1 t2 t3 ?_)
  · rw [ts]; frame_perm
  intro u up ur ua us cs
  have uv := (KeepRegsV.of_calleeSaved (rs := []) (by simp) cs).2.2
  obtain ⟨c19, _, _, c22, _, _, _, _, _, _, c29, _⟩ := cs
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next u up ur ua us (uv.trans tv) (c29.trans t29))
  unfold node
  frame_perm

end Harness.Sha2.Xpk24
