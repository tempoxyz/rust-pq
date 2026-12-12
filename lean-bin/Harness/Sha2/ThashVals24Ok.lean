import Harness.Sha2.ThashVals24Frame
import Harness.Sha2.ThashVals24Neon
import Harness.Sha2.ThashVals24Gather
import Harness.Sha2.ThashVals24Hash
import Harness.Sha2.ThashVals24Finish
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.ThashVals24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.C512
arm64_proof_prelude

/- T_l on the 51 SHA2-192 WOTS+ endpoints in strided block storage.
The compression state is arbitrary, not restricted to a test vector or to the IV. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem thash_vals_ok (hms : MemsetOk) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x22096c#64 thashValsSpec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, seed, a, bp, st, layer, tree, typ, kp, w2, w3, bs⟩ R s0 hpc hrun hpre hal
  simp only [thashValsSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hst, hbs⟩, hm⟩ := hpre
  have hac : (adc layer tree typ kp w2 w3).length = 22 := adc_length _ _ _ _ _ _
  rw [frame, memRegion_split' (b := (s0.sp - 2512#64) + 16#64) (N := 2304) (n := 22) (k := 2282) (b' := (s0.sp - 2512#64) + 38#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide), ThashVals16.mem22] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, hm⟩ := hm
  refine ⟨_, Satisfies.mono (Entails.of_eq ?_) hm, pro hms s0
    (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ ThashVals16.Tab2 ∗ (((s0.sp - 2512#64) + 16#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21]) ∗ (bp ↦ₛ bs) ∗
     memRegion out 24 ∗
     (seed ↦ₛ enc64 st) ∗
     memRegion ((s0.sp - 2512#64) + 2320#64) 64 ∗
     memRegion ((s0.sp - 2512#64) + 2384#64) 64 ∗
     (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
     stackFrameAt (s0.sp - 2512#64) 1376) _ _ hpc hrun hal ?_⟩
  · frame_perm
  intro u q pu ru au su u19 u20 u21 u22 u23 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (neon u (s0.sp - 2512#64) a bp layer tree typ kp w2 w3 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21
    (((s0.sp - 2512#64 + 38#64) ↦ₛ List.replicate 2282 0#8) ∗
     memRegion (s0.sp - 2512#64) 16 ∗
     savedRegs s0 q ∗
     (bp ↦ₛ bs) ∗
     memRegion out 24 ∗
     (seed ↦ₛ enc64 st) ∗
     memRegion ((s0.sp - 2512#64) + 2320#64) 64 ∗
     memRegion ((s0.sp - 2512#64) + 2384#64) 64 ∗
     (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
     stackFrameAt (s0.sp - 2512#64) 1376) _ _ pu ru au su (u22.trans hx2) (by rw [u23,su]) (u21.trans hx3) ?_)
  · frame_perm
  intro v pv rv av sv v21 v22 kv
  refine Harness.Sha2.Sched.pre_eq ?_ (gather hmc (adc layer tree typ kp w2 w3) bs hac hbs bp 50 0 v
    (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ ThashVals16.Tab2 ∗
     memRegion (s0.sp - 2512#64) 16 ∗
     savedRegs s0 q ∗
     memRegion out 24 ∗
     (seed ↦ₛ enc64 st) ∗
     memRegion ((s0.sp - 2512#64) + 2320#64) 64 ∗
     memRegion ((s0.sp - 2512#64) + 2384#64) 64 ∗
     (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
     stackFrameAt (s0.sp - 2512#64) 1376) _ _ rfl pv rv av v21 v22 (by rw [kv.1 _ (by decide),u23,su,sv]) ?_)
  · rw [sv,vpre_zero,List.append_nil]; frame_perm
  intro t pt rt at' st' kt
  have st0 := st'.trans sv
  refine Harness.Sha2.Sched.pre_eq ?_ (hash hms hmc t seed st (adc layer tree typ kp w2 w3) bs hst hac hbs
    (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ ThashVals16.Tab2 ∗
     memRegion (s0.sp - 2512#64) 16 ∗
     savedRegs s0 q ∗
     (bp ↦ₛ bs) ∗
     memRegion out 24) _ _ pt rt at' (by rw [kt.1 _ (by decide),kv.1 _ (by decide),u20,hx1]) ?_)
  · rw [st',sv]; simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub]; frame_perm
  intro e pe re ae se ke
  have se0 := se.trans st0
  refine Harness.Sha2.Sched.pre_eq ?_ (finish e out (SF.foldB st (workspace (adc layer tree typ kp w2 w3) bs) 10)
    (SF.foldB_length _ _ hst _) (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ ThashVals16.Tab2 ∗
     savedRegs s0 q ∗
     (bp ↦ₛ bs) ∗
     (seed ↦ₛ enc64 st) ∗
     memRegion ((s0.sp - 2512#64) + 2384#64) 64 ∗
     memRegion ((s0.sp - 2512#64) + 16#64) 2304 ∗
     (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
     stackFrameAt (s0.sp - 2512#64) 1376) _ _ pe re ae
    (by rw [ke.1 _ (by decide),kt.1 _ (by decide),kv.1 _ (by decide),u19,hx0]) ?_)
  · rw [se0,st0]; frame_perm
  intro y py ry ay sy ky
  have keep : KeepRegs [24#5, 25#5, 26#5, 27#5, 28#5] s0 y :=
    ku.trans ((KeepRegs.mono (by decide) (kv.trans kt)).trans ((KeepRegs.mono (by decide) ke).trans ky))
  refine Harness.Sha2.Sched.pre_eq ?_ (epi s0 y q
    ((out ↦ₛ (SF.digest (SF.foldB st (workspace (adc layer tree typ kp w2 w3) bs) 10)).take 24) ∗
     memRegion (s0.sp - 2512#64) 16 ∗
     memRegion ((s0.sp - 2512#64) + 2320#64) 64 ∗
     Ad a layer tree typ kp w2 w3 ∗ Tables ∗ ThashVals16.Tab2 ∗
     (bp ↦ₛ bs) ∗
     (seed ↦ₛ enc64 st) ∗
     memRegion ((s0.sp - 2512#64) + 2384#64) 64 ∗
     memRegion ((s0.sp - 2512#64) + 16#64) 2304 ∗
     (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
     stackFrameAt (s0.sp - 2512#64) 1376) _ py ry ay (sy.trans se0) keep ?_)
  · rw [se0]; frame_perm
  intro sf pf rf sp hf
  refine ⟨fun h => Satisfies.mono (sepConj_mono_left ?_) h, sp, hf⟩
  simp only [thashValsSpec]
  rw [result_eq _ _ _ hac hbs, frame]
  exact Entails.trans (sepConj_mono_left (clearSaved s0 q)) (Entails.of_eq (by frame_perm))

end Harness.Sha2.ThashVals24
