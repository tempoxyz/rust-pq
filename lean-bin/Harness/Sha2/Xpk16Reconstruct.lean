import Harness.Sha2.Xpk16Calls
import Harness.Sha2.Xmss16Node
import Harness.Sha2.Xpk16Run
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Chunks KeccakBin.Round
arm64_proof_prelude

/- The entire batched WOTS+ reconstruction, including bytes of the signature
and the actual digit buffer returned by the allocator. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem reconstruct (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (seed dp sigp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (pk sig msg : List (BitVec 8)) (hs : 560 ≤ sig.length) (hm : msg.length = 16) (hL : sig.length < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218e18#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Regs s sigp sig.length tree kp 0)
    (next : ∀ t : State, t.pc = 0x218f40#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 (.gpr 21#5) = tree →
      t.readReg64 (.gpr 22#5) = BitVec.setWidth 64 kp →
      t.readReg64 (.gpr 27#5) = seed →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 4496#64) 28 ∗
       ((s.sp + 192#64) ↦₆₄ dp) ∗
       ((s.sp + 200#64) ↦₆₄ 35#64) ∗
       ((s.sp + 48#64) ↦₆₄ seed) ∗
       Slots s.sp sig.length layer tree kp ∗
       ((s.sp + 56#64) ↦₆₄ tree) ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       ((s.sp + 168#64) ↦ₛ node pk layer tree kp sig msg) ∗
       memRegion (s.sp + 208#64) 2240 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 4496#64) 28 ∗
       ((s.sp + 192#64) ↦₆₄ dp) ∗
       ((s.sp + 200#64) ↦₆₄ 35#64) ∗
       ((s.sp + 48#64) ↦₆₄ seed) ∗
       Slots s.sp sig.length layer tree kp ∗
       ((s.sp + 56#64) ↦₆₄ tree) ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       memRegion (s.sp + 168#64) 16 ∗
       ((s.sp + 208#64) ↦ₛ List.replicate 2240 0#8) ∗ F) post := by
  refine Xmss16.sepWP_ad28 fun z1 z0 z2 z3 z4 z5 => ?_
  change SepWP Harness.Text.textProg target s
      (Ad (s.sp + 4496#64) z0 z1 z2 z3 z4 z5 ∗
       ((s.sp + 192#64) ↦₆₄ dp) ∗
       ((s.sp + 200#64) ↦₆₄ 35#64) ∗
       ((s.sp + 48#64) ↦₆₄ seed) ∗
       Slots s.sp sig.length layer tree kp ∗
       ((s.sp + 56#64) ↦₆₄ tree) ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       memRegion (s.sp + 168#64) 16 ∗
       ((s.sp + 208#64) ↦ₛ List.replicate 2240 0#8) ∗ F) post
  refine Harness.Sha2.Sched.pre_eq ?_ (fill hmc hms s sigp layer tree kp sig hs hL
    (Ad (s.sp + 4496#64) z0 z1 z2 z3 z4 z5 ∗
       ((s.sp + 192#64) ↦₆₄ dp) ∗
       ((s.sp + 200#64) ↦₆₄ 35#64) ∗
       ((s.sp + 48#64) ↦₆₄ seed) ∗
       ((s.sp + 56#64) ↦₆₄ tree) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       memRegion (s.sp + 168#64) 16 ∗ F) target post hpc hrun hal r ?_)
  · frame_perm
  intro t tp tr ta ts tv tc
  obtain ⟨x19, x20, x22, x23, x24, x25, x26, x27, x28, x29⟩ := tc
  refine Harness.Sha2.Sched.pre_eq ?_ (chains hmc hms t seed dp layer tree kp pk sig msg hs hm
    (Ad (s.sp + 4496#64) z0 z1 z2 z3 z4 z5 ∗
       Slots s.sp sig.length layer tree kp ∗
       ((s.sp + 56#64) ↦₆₄ tree) ∗
       (sigp ↦ₛ sig) ∗
       memRegion (s.sp + 168#64) 16 ∗
       Tables ∗
       ThashVals16.Tab2 ∗ F) target post tp tr ta x22 ?_)
  · rw [ts]; frame_perm
  intro u up ur ua us uv t27 t22
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (hash_pk hmc hms u seed layer tree kp pk sig msg hs hm z0 z1 z2 z3 z4 z5
    (((s.sp + 192#64) ↦₆₄ dp) ∗
       ((s.sp + 200#64) ↦₆₄ 35#64) ∗
       ((s.sp + 48#64) ↦₆₄ seed) ∗
       (sigp ↦ₛ sig) ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 (sig.length / 16)) ∗
       ((s.sp + 64#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 72#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 8 16))) ∗
       ((s.sp + 88#64) ↦₆₄ 0#64) ∗
       ((s.sp + 96#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 16 16))) ∗
       ((s.sp + 104#64) ↦₆₄ 0#64) ∗
       ((s.sp + 112#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 24 16))) ∗
       ((s.sp + 120#64) ↦₆₄ 0#64) ∗
       ((s.sp + 128#64) ↦₆₄ (((be32 kp).extractLsb' 24 16) ++ ((be32 kp).extractLsb' 16 16) ++ ((be32 kp).extractLsb' 8 16) ++ ((be32 kp).extractLsb' 0 16))) ∗
       ((s.sp + 136#64) ↦₆₄ 0#64) ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗ F) target post up ur ua t27 t22 ?_)
  · rw [us];simp only [Slots];frame_perm
  intro v vp vr va vs vv t21 t22 t27
  rw [us] at vs ⊢
  have ad : Ad (s.sp + 4496#64) layer tree 1#32 kp 0#32 0#32 ⊢ memRegion (s.sp + 4496#64) 28 :=
    Xmss16.ad_mem _ _ _ _ _ _ _
  have bs : ((s.sp + 208#64) ↦ₛ pkBlocks pk layer tree kp sig msg) ⊢ memRegion (s.sp + 208#64) 2240 := by
    have hh := pointsToBytes_entails_memRegion (s.sp + 208#64) (pkBlocks pk layer tree kp sig msg)
    rwa [pkBlocks_length _ _ _ _ _ _ hs hm] at hh
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.weaken_pre (sepConj_mono ad
    (sepConj_mono_left (Q := ((s.sp + 192#64) ↦₆₄ dp) ∗
       ((s.sp + 200#64) ↦₆₄ 35#64) ∗
       ((s.sp + 48#64) ↦₆₄ seed) ∗
       Slots s.sp sig.length layer tree kp ∗
       ((s.sp + 56#64) ↦₆₄ tree) ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       ((s.sp + 168#64) ↦ₛ node pk layer tree kp sig msg) ∗ F) bs)) ?_)
  · simp only [Slots]; frame_perm
  refine Harness.Sha2.Sched.pre_eq ?_ (next v vp vr va vs (vv.trans (uv.trans tv)) t21 t22 t27)
  simp only [Slots]
  frame_perm

end Harness.Sha2.Xpk16
