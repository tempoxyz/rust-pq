/-
`slh_verify_internal::<32>` from the passed length check (`0x22e0cc`) to the call of `h_msg`:
`PK.root` copied to `sp + 0x18` (read as halfwords), and the call's arguments.
-/
import Harness.Shake.Vfy32Pro
import Harness.Shake.Vfy24Args
import Harness.Shake.Fpk32Climb
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Xmss16

namespace Harness.Shake.Vfy32

arm64_proof_prelude

/-- The root's sixteen halfwords at `0x123002a`. -/
abbrev Root32 (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 : BitVec 16) : SepProp :=
  (0x123002a#64 ↦₁₆ h0) ∗ (0x123002c#64 ↦₁₆ h1) ∗ (0x123002e#64 ↦₁₆ h2) ∗ (0x1230030#64 ↦₁₆ h3) ∗
  (0x1230032#64 ↦₁₆ h4) ∗ (0x1230034#64 ↦₁₆ h5) ∗ (0x1230036#64 ↦₁₆ h6) ∗ (0x1230038#64 ↦₁₆ h7) ∗
  (0x123003a#64 ↦₁₆ h8) ∗ (0x123003c#64 ↦₁₆ h9) ∗ (0x123003e#64 ↦₁₆ h10) ∗ (0x1230040#64 ↦₁₆ h11) ∗
  (0x1230042#64 ↦₁₆ h12) ∗ (0x1230044#64 ↦₁₆ h13) ∗ (0x1230046#64 ↦₁₆ h14) ∗ (0x1230048#64 ↦₁₆ h15)

theorem root32_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 : BitVec 8) :
    (0x123002a#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31]) =
      Root32 (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) (c17 ++ c16) (c19 ++ c18) (c21 ++ c20) (c23 ++ c22) (c25 ++ c24) (c27 ++ c26) (c29 ++ c28) (c31 ++ c30) := by
  simp only [Root32, ← pointsToBytes2_eq_pointsTo16]
  rw [show [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31] =
    [c0, c1] ++ ([c2, c3] ++ ([c4, c5] ++ ([c6, c7] ++ ([c8, c9] ++ ([c10, c11] ++ ([c12, c13] ++ ([c14, c15] ++ ([c16, c17] ++ ([c18, c19] ++ ([c20, c21] ++ ([c22, c23] ++ ([c24, c25] ++ ([c26, c27] ++ ([c28, c29] ++ ([c30, c31]))))))))))))))) from rfl]
  simp only [pointsToBytes_append, List.length_cons, List.length_nil, Nat.reduceAdd,
    BitVec.reduceAdd]

abbrev KA32 : List (BitVec 5) := [19#5, 20#5, 22#5, 23#5, 24#5, 26#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
theorem vargs (s : State) (P : BitVec 64) (m : Nat) (rt : List (BitVec 8)) (hrt : rt.length = 32)
    (v0 v1 v2 v3 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e0cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = P)
    (hnext : ∀ s1 : State, s1.pc = 0x22c6c8#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp → s1.readReg64 .lr = 0x22e180#64 →
      s1.readReg64 (.gpr 0#5) = s.sp + 56#64 → s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 m →
      s1.readReg64 (.gpr 2#5) = 0x123004a#64 → s1.readReg64 (.gpr 3#5) = 0x123000a#64 →
      s1.readReg64 (.gpr 4#5) = 0x123002a#64 → s1.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 1#5) →
      s1.readReg64 (.gpr 6#5) = s.readReg64 (.gpr 2#5) → s1.readReg64 (.gpr 21#5) = P →
      s1.readReg64 (.gpr 25#5) = s.readReg64 (.gpr 3#5) → s1.readReg64 (.gpr 27#5) = 0x123000a#64 →
      KeepRegsV KA32 s s1 →
      SepWP Harness.Text.textProg target s1
        (((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (0x123002a#64 ↦ₛ rt) ∗ ((s.sp + 24#64) ↦ₛ rt) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (0x123002a#64 ↦ₛ rt) ∗
       ((s.sp + 24#64) ↦₆₄ v0) ∗ ((s.sp + 32#64) ↦₆₄ v1) ∗ ((s.sp + 40#64) ↦₆₄ v2) ∗
       ((s.sp + 48#64) ↦₆₄ v3) ∗ F) post := by
  have hcode := vfy32_hasCode
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, rfl⟩ := Fpk32.len32 rt hrt
  rw [root32_eq]
  simp only [Root32]
  wp_sym_steps 45
  simp only [Vfy16.rootw, Vfy24.rootw2]
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [root32_eq, Fpk32.split32 (s.sp + 24#64), pointsToBytes8_eq_pointsTo64,
      pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
      show s.sp + 24#64 + 8#64 = s.sp + 32#64 from by bv_omega,
      show s.sp + 24#64 + 16#64 = s.sp + 40#64 from by bv_omega,
      show s.sp + 24#64 + 24#64 = s.sp + 48#64 from by bv_omega]
    simp only [Root32, wp_norm]
    ac_rfl
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KA32, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Vfy32
