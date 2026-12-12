import Harness.Sha2.Xpk32Calls
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Chunks KeccakBin.Round
arm64_proof_prelude

/-- Apply the per-signature WOTS+ digits, read from writable allocation, not a table. -/
theorem chains (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (seed dp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (pk sig msg : List (BitVec 8)) (hs : 2144 ≤ sig.length) (hm : msg.length = 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2275ac#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x2275d0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 (.gpr 19#5) = seed →
      SepWP Harness.Text.textProg target t
      (((s.sp + 320#64) ↦₆₄ dp) ∗
       ((s.sp + 328#64) ↦₆₄ 67#64) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 336#64) ↦ₛ pkBlocks pk layer tree kp sig msg) ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       KTab ∗
       stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 320#64) ↦₆₄ dp) ∗
       ((s.sp + 328#64) ↦₆₄ 67#64) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 336#64) ↦ₛ sigBlocks layer tree kp sig 67) ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       KTab ∗
       stackFrameAt s.sp skbFrame ∗ F) post := by
  refine to_chain s seed dp _ target post hpc hrun hal  ?_
  intro t tp tr ta ts tv tl t0 t1 t2 t3 t4 t5 t6 t19
  have hd : (digits msg).length = 67 := Harness.Shake.Xpk32.wdig_length msg hm
  refine Harness.Sha2.Sched.pre_eq ?_ (run_chains (Chain32.chain_with false true hms hmc)
    t (seed + 96#64) (s.sp + 336#64) dp (digits msg) hd (seedSt pk) (sigBlocks layer tree kp sig 67)
    (seedSt_length pk) (blocks_len layer tree kp sig hs 67 (by decide))
    (((s.sp + 320#64) ↦₆₄ dp) ∗
       ((s.sp + 328#64) ↦₆₄ 67#64) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗ F) 0x2275d0#64 target post tp tr ta tl t0 t1 t2 t3 t4 t5 t6 ?_)
  · rw [ts]; frame_perm
  intro u up ur ua us cs
  have uv := (KeepRegsV.of_calleeSaved (rs := []) (by simp) cs).2.2
  obtain ⟨c19, _, _, _, _, _, _, _, _, _, _, _⟩ := cs
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next u up ur ua us (uv.trans tv) (c19.trans t19))
  unfold pkBlocks
  frame_perm

/-- Endpoint blocks are hashed with a WOTS_PK address whose last two words are clear. -/
theorem hash_pk (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (seed : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (pk sig msg : List (BitVec 8)) (hs : 2144 ≤ sig.length) (hm : msg.length = 32) (z0 : BitVec 32) (z1 : BitVec 64) (z2 z3 z4 z5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2275d0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = seed)
    (next : ∀ t : State, t.pc = 0x227610#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 120#64) ↦₆₄ tree) ∗
       ((s.sp + 276#64) ↦₃₂ layer) ∗
       ((s.sp + 136#64) ↦₃₂ kp) ∗
       Ad (s.sp + 4624#64) layer tree 1#32 kp 0#32 0#32 ∗
       ((s.sp + 280#64) ↦ₛ node pk layer tree kp sig msg) ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       ((s.sp + 336#64) ↦ₛ pkBlocks pk layer tree kp sig msg) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 120#64) ↦₆₄ tree) ∗
       ((s.sp + 276#64) ↦₃₂ layer) ∗
       ((s.sp + 136#64) ↦₃₂ kp) ∗
       Ad (s.sp + 4624#64) z0 z1 z2 z3 z4 z5 ∗
       memRegion (s.sp + 280#64) 32 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       ((s.sp + 336#64) ↦ₛ pkBlocks pk layer tree kp sig msg) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗ F) post := by
  refine to_hash s seed layer tree kp z0 z1 z2 z3 z4 z5 _ target post
    hpc hrun hal x19 ?_
  intro t tp tr ta ts tv tl t0 t1 t2 t3
  refine Harness.Sha2.Sched.pre_eq ?_ (Wots32.call_tv (ThashVals32.thash_vals_ok hms hmc) t (s.sp + 280#64) seed (s.sp + 4624#64) (s.sp + 336#64)
    (seedSt512 pk) layer tree 1#32 kp 0#32 0#32 (pkBlocks pk layer tree kp sig msg)
    (seedSt512_length pk) (pkBlocks_length pk layer tree kp sig msg hs hm)
    (((s.sp + 120#64) ↦₆₄ tree) ∗
       ((s.sp + 276#64) ↦₃₂ layer) ∗
       ((s.sp + 136#64) ↦₃₂ kp) ∗ F) 0x227610#64 target post tp tr ta tl t0 t1 t2 t3 ?_)
  · rw [ts]; frame_perm
  intro u up ur ua us cs
  have uv := (KeepRegsV.of_calleeSaved (rs := []) (by simp) cs).2.2

  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next u up ur ua us (uv.trans tv) )
  unfold node
  frame_perm

end Harness.Sha2.Xpk32
