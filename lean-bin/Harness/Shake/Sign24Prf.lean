/- SHAKE PRF_msg up to H_msg. This includes the empty-message branch. -/
import Harness.Shake.Sign24Send
import Harness.Shake.Sign24Loops
import Harness.Shake.Sign24Rand
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
open Harness.Shake.Start24
open Harness.Shake.Xmss16 (atom_weaken)

namespace Harness.Shake.Sign24

arm64_proof_prelude

set_option maxHeartbeats 18000000 in
theorem stail (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (k : Nat)
    (hk : k < 136) (p m : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d024#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = p)
    (hnext : ∀ sf : State, sf.pc = 0x22d108#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      sf.readReg64 .x0 = s.sp + 184#64 → sf.readReg64 .x1 = m →
      sf.readReg64 .x2 = s.sp + 160#64 → sf.readReg64 (.gpr 3#5) = 0x1244672#64 →
      sf.readReg64 (.gpr 4#5) = 0x124468a#64 →
      sf.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 22#5) →
      sf.readReg64 (.gpr 6#5) = s.readReg64 (.gpr 20#5) →
      sf.readReg64 (.gpr 23#5) = 0x1244672#64 → KeepRegs KpP s sf →
      SepWP Harness.Text.textProg target sf
        (memRegion (s.sp + 440#64) 208 ∗ memRegion (s.sp + 648#64) 208 ∗
         ((s.sp + 160#64) ↦ₛ Sponge.finishRef A k 24) ∗ rc ∗ stackFrameAt s.sp 176 ∗
         memRegion (s.sp + 408#64) 24 ∗ ((p + 8#64) ↦₆₄ᵣ m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 440#64) ↦₆₄* A) ∗ ((s.sp + 640#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       memRegion (s.sp + 648#64) 208 ∗ rc ∗ stackFrameAt s.sp 176 ∗
       memRegion (s.sp + 408#64) 24 ∗ ((p + 8#64) ↦₆₄ᵣ m) ∗ memRegion (s.sp + 160#64) 24 ∗ F) post := by
  refine sepWP_of_pre_eq ?_ (takeR hmc s A hA k hk
    (((p + 8#64) ↦₆₄ᵣ m) ∗ memRegion (s.sp + 160#64) 24 ∗ F) target post hpc hrun hal ?_)
  · ac_rfl
  intro s1 pc1 run1 al1 sp1 h1
  have hb := Xpk24.finishRef_length A k 24
  refine sepWP_of_pre_eq ?_ (deliver s1 _ hb p m
    (memRegion (s.sp + 440#64) 208 ∗ memRegion (s.sp + 648#64) 208 ∗ rc ∗
     stackFrameAt s.sp 176 ∗ F) target post pc1 run1 al1 (by rw [h1.1 28#5 (by decide),hx28]) ?_)
  · rw [sp1];ac_rfl
  intro sf hpcf hrunf half hspf hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx23 hk2
  rw [sp1] at hx0 hx2 ⊢
  wp_reframe [(s.sp + 408#64) ↦ₛ Sponge.finishRef A k 24]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length hb) ?_
  exact sepWP_of_pre_eq (by ac_rfl) (hnext sf hpcf hrunf half (hspf.trans sp1) hx0 hx1 hx2 hx3 hx4
    (by rw [hx5, h1.1 22#5 (by decide)]) (by rw [hx6, h1.1 20#5 (by decide)]) hx23 (KeepRegs.trans h1 hk2))

set_option maxHeartbeats 32000000 in
/-- The message part: `0x22d020` (after the `addrnd` loop) to the `h_msg` call. -/
theorem smsg (hmc : MemcpyOk) (s : State) (msg : List (BitVec 8)) (hmsg : msg.length < 2 ^ 64)
    (A : Sponge.Lanes) (hA : A.length = 25) (k : Nat) (hk : k < 136)
    (pm p m : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d020#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 k)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length)
    (hx22 : s.readReg64 (.gpr 22#5) = pm) (hx28 : s.readReg64 (.gpr 28#5) = p)
    (hnext : ∀ s' : State, s'.pc = 0x22d108#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 .x0 = s.sp + 184#64 → s'.readReg64 .x1 = m →
      s'.readReg64 .x2 = s.sp + 160#64 → s'.readReg64 (.gpr 3#5) = 0x1244672#64 →
      s'.readReg64 (.gpr 4#5) = 0x124468a#64 →
      s'.readReg64 (.gpr 5#5) = pm → s'.readReg64 (.gpr 6#5) = BitVec.ofNat 64 msg.length →
      s'.readReg64 (.gpr 23#5) = 0x1244672#64 → KeepRegs KpP s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (s.sp + 440#64) 208 ∗ memRegion (s.sp + 648#64) 208 ∗
         ((s.sp + 160#64) ↦ₛ Sponge.finishRef (Sponge.absorbL (A, k) msg).1
           (Sponge.absorbL (A, k) msg).2 24) ∗ (pm ↦ₛ msg) ∗ rc ∗ stackFrameAt s.sp 176 ∗
         memRegion (s.sp + 408#64) 24 ∗ ((p + 8#64) ↦₆₄ᵣ m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 440#64) ↦₆₄* A) ∗ ((s.sp + 640#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       memRegion (s.sp + 648#64) 208 ∗ (pm ↦ₛ msg) ∗ rc ∗ stackFrameAt s.sp 176 ∗ memRegion (s.sp + 408#64) 24 ∗ ((p + 8#64) ↦₆₄ᵣ m) ∗
       memRegion (s.sp + 160#64) 24 ∗ F) post := by
  have hcode := sign24_hasCode
  by_cases h0 : msg.length = 0
  · have hmn : msg = [] := List.eq_nil_of_length_eq_zero h0
    subst hmn
    wp_sym_step
    refine sepWP_of_pre_eq ?_ (stail hmc _ A hA k hk p m
      ((pm ↦ₛ []) ∗ F) target post ?_ ?_ ?_ ?_ ?_)
    · simp only [wp_norm]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm, hx28]
    intro s' hpc' hrun' hal' hsp' hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx23 hk'
    simp only [wp_norm] at hsp' hx0 hx2 hx5 hx6
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp' hx0 hx1 hx2 hx3 hx4
      (by rw [hx5, hx22]) (by rw [hx6, hx20]) hx23 ?_)
    · simp only [Sponge.absorbL, List.foldl_nil]; ac_rfl
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · rw [hk'.1 r hr]; simp [wp_norm]
      · rw [hk'.2.1]; simp [wp_norm]
      · rw [hk'.2.2]; simp [wp_norm]
  · wp_sym_step
    have hz : (s.readReg64 (.gpr 20#5) != 0#64) = true := by
      rw [hx20]; simp only [bne_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
    try simp only [hz, ite_true]
    wp_sym_steps 4
    refine sepWP_of_pre_eq ?_ (pm24_loop msg hmsg (msg.length - 1) _ (s.sp + 440#64) pm A k 0
      (memRegion (s.sp + 648#64) 208 ∗ memRegion (s.sp + 408#64) 24 ∗
        ((p + 8#64) ↦₆₄ᵣ m) ∗ memRegion (s.sp + 160#64) 24 ∗ F)
      target post hA hk (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [Inv_pm24, wp_norm]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm, hx8]
    · simp [wp_norm, hx20]
    · simp [wp_norm, hx22]
    · simp [wp_norm]
    intro s2 hpc2 hrun2 hal2 hsp2 hx82 _ hk2
    simp only [wp_norm, List.drop_zero] at hsp2 hx82
    simp only [List.drop_zero]
    have hA2 := Sponge.absorbL_length (A, k) msg hA
    have hk2' := Sponge.absorbL_pos (A, k) msg hk
    refine sepWP_of_pre_eq ?_ (stail hmc s2 _ hA2 _ hk2' p m
      ((pm ↦ₛ msg) ∗ F) target post hpc2 hrun2 hal2 ?_ ?_)
    · simp only [Inv_pm24, wp_norm]; rw [hsp2]; ac_rfl
    · rw [hk2.1 28#5 (by decide)]; simp [wp_norm, hx28]
    intro s' hpc' hrun' hal' hsp' hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx23 hk'
    rw [hsp2] at hsp' hx0 hx2
    have h20 : s2.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length := by
      rw [hk2.1 20#5 (by decide)]; simp [wp_norm, hx20]
    have h22 : s2.readReg64 (.gpr 22#5) = pm := by
      rw [hk2.1 22#5 (by decide)]; simp [wp_norm, hx22]
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp' hx0 hx1 hx2 hx3 hx4
      (by rw [hx5, h22]) (by rw [hx6, h20]) hx23 ?_)
    · rw [hsp2]; ac_rfl
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · rw [hk'.1 r hr, hk2.1 r hr]
        simp only [KpP, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
      · rw [hk'.2.1, hk2.2.1]; simp [wp_norm]
      · rw [hk'.2.2, hk2.2.2]; simp [wp_norm]

set_option maxHeartbeats 32000000 in
/-- `0x22cf48` (after `memset`) to the `h_msg` call: `R = SHAKE256(SK.prf ‖ addrnd ‖ M, 24)`. -/
theorem sprf (hmc : MemcpyOk) (s : State) (prf rnd msg : List (BitVec 8)) (hprf : prf.length = 24)
    (hrnd : rnd.length = 24) (hmsg : msg.length < 2 ^ 64)
    (pm p m : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cf48#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 440#64)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length)
    (hx22 : s.readReg64 (.gpr 22#5) = pm) (hx28 : s.readReg64 (.gpr 28#5) = p)
    (hnext : ∀ s' : State, s'.pc = 0x22d108#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 .x0 = s.sp + 184#64 → s'.readReg64 .x1 = m →
      s'.readReg64 .x2 = s.sp + 160#64 → s'.readReg64 (.gpr 3#5) = 0x1244672#64 →
      s'.readReg64 (.gpr 4#5) = 0x124468a#64 →
      s'.readReg64 (.gpr 5#5) = pm → s'.readReg64 (.gpr 6#5) = BitVec.ofNat 64 msg.length →
      s'.readReg64 (.gpr 23#5) = 0x1244672#64 → KeepRegs KpP s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (s.sp + 440#64) 208 ∗ memRegion (s.sp + 648#64) 208 ∗
         ((s.sp + 160#64) ↦ₛ Spec.shake256 (prf ++ rnd ++ msg) 24) ∗
         ((s.sp + 136#64) ↦ₛ prf) ∗ (0x12446a2#64 ↦ₛ rnd) ∗ (pm ↦ₛ msg) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ memRegion (s.sp + 408#64) 24 ∗ ((p + 8#64) ↦₆₄ᵣ m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 440#64) ↦ₛ List.replicate 208 0#8) ∗ memRegion (s.sp + 648#64) 208 ∗
       ((s.sp + 136#64) ↦ₛ prf) ∗ (0x12446a2#64 ↦ₛ rnd) ∗ (pm ↦ₛ msg) ∗ rc ∗
       stackFrameAt s.sp 176 ∗ memRegion (s.sp + 408#64) 24 ∗
       ((p + 8#64) ↦₆₄ᵣ m) ∗ memRegion (s.sp + 160#64) 24 ∗ F) post := by
  have hcode := sign24_hasCode
  rw [zero_bytes, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (pb24_loop prf hprf 23 _ (s.sp + 440#64) (s.sp + 136#64)
    Sponge.zeroLanes 0 0
    (memRegion (s.sp + 648#64) 208 ∗ (0x12446a2#64 ↦ₛ rnd) ∗ (pm ↦ₛ msg) ∗ memRegion (s.sp + 408#64) 24 ∗ ((p + 8#64) ↦₆₄ᵣ m) ∗ memRegion (s.sp + 160#64) 24 ∗ F)
    target post rfl (by decide) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_pb24, wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hx19]
  intro s1 hpc1 hrun1 hal1 hsp1 hx81 _ _ hk1
  simp only [wp_norm, List.drop_zero] at hsp1 hx81
  simp only [List.drop_zero]
  have hA1 := Sponge.absorbL_length (Sponge.zeroLanes, 0) prf rfl
  have hp1 := Sponge.absorbL_pos (Sponge.zeroLanes, 0) prf (by decide)
  rw [← hsp1] at hx19 ⊢
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (pr_loop rnd hrnd 23 _ (s1.sp + 440#64) 0x1244640#64 _ _ 0
    (memRegion (s1.sp + 648#64) 208 ∗ ((s1.sp + 136#64) ↦ₛ prf) ∗ (pm ↦ₛ msg) ∗ memRegion (s1.sp + 408#64) 24 ∗ ((p + 8#64) ↦₆₄ᵣ m) ∗ memRegion (s1.sp + 160#64) 24 ∗ F)
    target post hA1 hp1 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_pb24, Inv_pr, wp_norm]; rw [hsp1]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun1]
  · unfold State.spAligned at *; simpa [wp_norm] using hal1
  · simp [wp_norm, hx81]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hsp1]
  intro s2 hpc2 hrun2 hal2 hsp2 hx82 _ _ hk2
  simp only [wp_norm, List.drop_zero] at hsp2 hx82
  simp only [List.drop_zero]
  have hA2 := Sponge.absorbL_length _ rnd hA1
  have hp2 := Sponge.absorbL_pos _ rnd hp1
  have h20 : s2.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length := by
    rw [hk2.1 20#5 (by decide)]; simp only [wp_norm]; rw [hk1.1 20#5 (by decide)]
    simp [wp_norm, hx20]
  have h22 : s2.readReg64 (.gpr 22#5) = pm := by
    rw [hk2.1 22#5 (by decide)]; simp only [wp_norm]; rw [hk1.1 22#5 (by decide)]
    simp [wp_norm, hx22]
  have h28 : s2.readReg64 (.gpr 28#5) = p := by
    rw [hk2.1 28#5 (by decide)]; simp only [wp_norm]; rw [hk1.1 28#5 (by decide)]
    simp [wp_norm, hx28]
  refine sepWP_of_pre_eq ?_ (smsg hmc s2 msg hmsg _ hA2 _ hp2 pm p m
    (((s1.sp + 136#64) ↦ₛ prf) ∗ (0x12446a2#64 ↦ₛ rnd) ∗ F) target post hpc2 hrun2 hal2 hx82
    h20 h22 h28 ?_)
  · simp only [Inv_pr, wp_norm]; rw [hsp2]; ac_rfl
  intro s' hpc' hrun' hal' hsp' hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx23 hk'
  rw [hsp2] at hsp' hx0 hx2
  rw [hsp1] at hsp' hx0 hx2
  have hR : Sponge.finishRef (Sponge.absorbL (Sponge.absorbL (Sponge.absorbL
      (Sponge.zeroLanes, 0) prf) rnd) msg).1 (Sponge.absorbL (Sponge.absorbL (Sponge.absorbL
      (Sponge.zeroLanes, 0) prf) rnd) msg).2 24 = Spec.shake256 (prf ++ rnd ++ msg) 24 := by
    rw [Sponge.shake256_eq, Sponge.absorbL_append, Sponge.absorbL_append]
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp' hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx23 ?_)
  · rw [hsp2, hsp1, ← hR]
    have e1 : ∀ q : Sponge.Lanes × Nat, (q.1, q.2) = q := fun _ => rfl
    simp only [e1]
    ac_rfl
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KpP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h <;> subst h <;>
        (rw [hk'.1 _ (by decide), hk2.1 _ (by decide)]; simp only [wp_norm]
         rw [hk1.1 _ (by decide)]; simp [wp_norm])
    · rw [hk'.2.1, hk2.2.1]; simp only [wp_norm]; rw [hk1.2.1]; simp [wp_norm]
    · rw [hk'.2.2, hk2.2.2]; simp only [wp_norm]; rw [hk1.2.2]; simp [wp_norm]

end Harness.Shake.Sign24
