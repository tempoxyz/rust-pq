import Harness.Sha2.Xpk16Calls
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Chunks KeccakBin.Round
arm64_proof_prelude

/-- Apply the per-signature WOTS+ digits, read from writable allocation, not a table. -/
theorem chains (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (seed dp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (pk sig msg : List (BitVec 8)) (hs : 560 ≤ sig.length) (hm : msg.length = 16) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218ee0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 kp)
    (next : ∀ t : State, t.pc = 0x218f04#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 (.gpr 27#5) = seed →
      t.readReg64 (.gpr 22#5) = BitVec.setWidth 64 kp →
      SepWP Harness.Text.textProg target t
      (((s.sp + 192#64) ↦₆₄ dp) ∗
       ((s.sp + 200#64) ↦₆₄ 35#64) ∗
       ((s.sp + 48#64) ↦₆₄ seed) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 208#64) ↦ₛ pkBlocks pk layer tree kp sig msg) ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       KTab ∗
       stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 192#64) ↦₆₄ dp) ∗
       ((s.sp + 200#64) ↦₆₄ 35#64) ∗
       ((s.sp + 48#64) ↦₆₄ seed) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 208#64) ↦ₛ sigBlocks layer tree kp sig 35) ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       KTab ∗
       stackFrameAt s.sp skbFrame ∗ F) post := by
  refine to_chain s seed dp kp _ target post hpc hrun hal x22  ?_
  intro t tp tr ta ts tv tl t0 t1 t2 t3 t4 t5 t6 t27 t22
  have hd : (digits msg).length = 35 := Harness.Shake.Xpk16.wdig_length msg hm
  refine Harness.Sha2.Sched.pre_eq ?_ (run_chains (Chain16.chain_with false true hms hmc)
    t (seed + 64#64) (s.sp + 208#64) dp (digits msg) hd (seedSt pk) (sigBlocks layer tree kp sig 35)
    (seedSt_length pk) (blocks_len layer tree kp sig hs 35 (by decide))
    (((s.sp + 192#64) ↦₆₄ dp) ∗
       ((s.sp + 200#64) ↦₆₄ 35#64) ∗
       ((s.sp + 48#64) ↦₆₄ seed) ∗ F) 0x218f04#64 target post tp tr ta tl t0 t1 t2 t3 t4 t5 t6 ?_)
  · rw [ts]; frame_perm
  intro u up ur ua us cs
  have uv := (KeepRegsV.of_calleeSaved (rs := []) (by simp) cs).2.2
  obtain ⟨_, _, c21, c22, _, _, _, _, c27, _, _, _⟩ := cs
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next u up ur ua us (uv.trans tv) (c27.trans t27) (c22.trans t22))
  unfold pkBlocks
  frame_perm

/-- Endpoint blocks are hashed with a WOTS_PK address whose last two words are clear. -/
theorem hash_pk (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (seed : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (pk sig msg : List (BitVec 8)) (hs : 560 ≤ sig.length) (hm : msg.length = 16) (z0 : BitVec 32) (z1 : BitVec 64) (z2 z3 z4 z5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218f04#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = seed)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 kp)
    (next : ∀ t : State, t.pc = 0x218f40#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 (.gpr 21#5) = tree →
      t.readReg64 (.gpr 22#5) = BitVec.setWidth 64 kp →
      t.readReg64 (.gpr 27#5) = seed →
      SepWP Harness.Text.textProg target t
      (((s.sp + 56#64) ↦₆₄ tree) ∗
       ((s.sp + 164#64) ↦₃₂ layer) ∗
       Ad (s.sp + 4496#64) layer tree 1#32 kp 0#32 0#32 ∗
       ((s.sp + 168#64) ↦ₛ node pk layer tree kp sig msg) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 208#64) ↦ₛ pkBlocks pk layer tree kp sig msg) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 56#64) ↦₆₄ tree) ∗
       ((s.sp + 164#64) ↦₃₂ layer) ∗
       Ad (s.sp + 4496#64) z0 z1 z2 z3 z4 z5 ∗
       memRegion (s.sp + 168#64) 16 ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 208#64) ↦ₛ pkBlocks pk layer tree kp sig msg) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗ F) post := by
  refine to_hash s seed layer tree kp z0 z1 z2 z3 z4 z5 _ target post
    hpc hrun hal x27 x22 ?_
  intro t tp tr ta ts tv tl t0 t1 t2 t3 t21 t22 t27
  refine Harness.Sha2.Sched.pre_eq ?_ (Wots16.call_tv (ThashVals16.thash_vals_ok (Sched.sched_ok hms hmc) hms hmc) t (s.sp + 168#64) seed (s.sp + 4496#64) (s.sp + 208#64)
    (seedSt pk) layer tree 1#32 kp 0#32 0#32 (pkBlocks pk layer tree kp sig msg)
    (seedSt_length pk) (pkBlocks_length pk layer tree kp sig msg hs hm)
    (((s.sp + 56#64) ↦₆₄ tree) ∗
       ((s.sp + 164#64) ↦₃₂ layer) ∗ F) 0x218f40#64 target post tp tr ta tl t0 t1 t2 t3 ?_)
  · rw [ts]; frame_perm
  intro u up ur ua us cs
  have uv := (KeepRegsV.of_calleeSaved (rs := []) (by simp) cs).2.2
  obtain ⟨_, _, c21, c22, _, _, _, _, c27, _, _, _⟩ := cs
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next u up ur ua us (uv.trans tv) (c21.trans t21) (c22.trans t22) (c27.trans t27))
  unfold node
  frame_perm

end Harness.Sha2.Xpk16
