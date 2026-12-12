import Harness.Sha2.Xpk32Calls
import Harness.Sha2.Xmss16Node
import Harness.Sha2.Xpk32Run
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Chunks KeccakBin.Round
arm64_proof_prelude

/- The entire batched WOTS+ reconstruction, including bytes of the signature
and the actual digit buffer returned by the allocator. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem reconstruct (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (seed dp sigp : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (pk sig msg : List (BitVec 8)) (hs : 2144 ≤ sig.length) (hm : msg.length = 32) (hL : sig.length < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2274bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Regs s sigp sig.length tree kp 0)
    (next : ∀ t : State, t.pc = 0x227610#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 4624#64) 28 ∗
       ((s.sp + 320#64) ↦₆₄ dp) ∗
       ((s.sp + 328#64) ↦₆₄ 67#64) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       Slots s.sp sig.length layer tree kp ∗
       ((s.sp + 120#64) ↦₆₄ tree) ∗
       ((s.sp + 136#64) ↦₃₂ kp) ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       ((s.sp + 280#64) ↦ₛ node pk layer tree kp sig msg) ∗
       memRegion (s.sp + 336#64) 4288 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 4624#64) 28 ∗
       ((s.sp + 320#64) ↦₆₄ dp) ∗
       ((s.sp + 328#64) ↦₆₄ 67#64) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       Slots s.sp sig.length layer tree kp ∗
       ((s.sp + 120#64) ↦₆₄ tree) ∗
       ((s.sp + 136#64) ↦₃₂ kp) ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       memRegion (s.sp + 280#64) 32 ∗
       ((s.sp + 336#64) ↦ₛ List.replicate 4288 0#8) ∗ F) post := by
  refine Xmss16.sepWP_ad28 fun z1 z0 z2 z3 z4 z5 => ?_
  change SepWP Harness.Text.textProg target s
      (Ad (s.sp + 4624#64) z0 z1 z2 z3 z4 z5 ∗
       ((s.sp + 320#64) ↦₆₄ dp) ∗
       ((s.sp + 328#64) ↦₆₄ 67#64) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       Slots s.sp sig.length layer tree kp ∗
       ((s.sp + 120#64) ↦₆₄ tree) ∗
       ((s.sp + 136#64) ↦₃₂ kp) ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       memRegion (s.sp + 280#64) 32 ∗
       ((s.sp + 336#64) ↦ₛ List.replicate 4288 0#8) ∗ F) post
  refine Harness.Sha2.Sched.pre_eq ?_ (fill hmc hms s sigp layer tree kp sig hs hL
    (Ad (s.sp + 4624#64) z0 z1 z2 z3 z4 z5 ∗
       ((s.sp + 320#64) ↦₆₄ dp) ∗
       ((s.sp + 328#64) ↦₆₄ 67#64) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       ((s.sp + 120#64) ↦₆₄ tree) ∗
       ((s.sp + 136#64) ↦₃₂ kp) ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       memRegion (s.sp + 280#64) 32 ∗ F) target post hpc hrun hal r ?_)
  · frame_perm
  intro t tp tr ta ts tv tc

  refine Harness.Sha2.Sched.pre_eq ?_ (chains hmc hms t seed dp layer tree kp pk sig msg hs hm
    (Ad (s.sp + 4624#64) z0 z1 z2 z3 z4 z5 ∗
       Slots s.sp sig.length layer tree kp ∗
       ((s.sp + 120#64) ↦₆₄ tree) ∗
       ((s.sp + 136#64) ↦₃₂ kp) ∗
       (sigp ↦ₛ sig) ∗
       memRegion (s.sp + 280#64) 32 ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗ F) target post tp tr ta ?_)
  · rw [ts]; frame_perm
  intro u up ur ua us uv t19
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (hash_pk hmc hms u seed layer tree kp pk sig msg hs hm z0 z1 z2 z3 z4 z5
    (((s.sp + 320#64) ↦₆₄ dp) ∗
       ((s.sp + 328#64) ↦₆₄ 67#64) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       (sigp ↦ₛ sig) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 8 16))) ∗
       ((s.sp + 152#64) ↦₆₄ 0#64) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 16 16))) ∗
       ((s.sp + 168#64) ↦₆₄ 0#64) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 24 16))) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       ((s.sp + 192#64) ↦₆₄ (((be32 kp).extractLsb' 24 16) ++ ((be32 kp).extractLsb' 16 16) ++ ((be32 kp).extractLsb' 8 16) ++ ((be32 kp).extractLsb' 0 16))) ∗
       ((s.sp + 200#64) ↦₆₄ 0#64) ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗ F) target post up ur ua t19 ?_)
  · rw [us];simp only [Slots];frame_perm
  intro v vp vr va vs vv
  rw [us] at vs ⊢
  have ad : Ad (s.sp + 4624#64) layer tree 1#32 kp 0#32 0#32 ⊢ memRegion (s.sp + 4624#64) 28 :=
    Xmss16.ad_mem _ _ _ _ _ _ _
  have bs : ((s.sp + 336#64) ↦ₛ pkBlocks pk layer tree kp sig msg) ⊢ memRegion (s.sp + 336#64) 4288 := by
    have hh := pointsToBytes_entails_memRegion (s.sp + 336#64) (pkBlocks pk layer tree kp sig msg)
    rwa [pkBlocks_length _ _ _ _ _ _ hs hm] at hh
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.weaken_pre (sepConj_mono ad
    (sepConj_mono_left (Q := ((s.sp + 320#64) ↦₆₄ dp) ∗
       ((s.sp + 328#64) ↦₆₄ 67#64) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       Slots s.sp sig.length layer tree kp ∗
       ((s.sp + 120#64) ↦₆₄ tree) ∗
       ((s.sp + 136#64) ↦₃₂ kp) ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp skbFrame ∗
       (dp ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       Fifteens ∗
       ((s.sp + 280#64) ↦ₛ node pk layer tree kp sig msg) ∗ F) bs)) ?_)
  · simp only [Slots]; frame_perm
  refine Harness.Sha2.Sched.pre_eq ?_ (next v vp vr va vs (vv.trans (uv.trans tv)) )
  simp only [Slots]
  frame_perm

end Harness.Sha2.Xpk32
