/-
`slh_verify_internal::<24>` from the passed length check (`0x22dc20`) to the call of `h_msg`:
`PK.root` copied to `sp + 0x10` (read as halfwords), and the call's arguments.
-/
import Harness.Shake.Vfy24Pro
import Harness.Shake.Vfy16Cmp
import Harness.Shake.Fpk24Climb
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Xmss16

namespace Harness.Shake.Vfy24

arm64_proof_prelude

/-- The root's twelve halfwords at `0x1230022`. -/
abbrev Root24 (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 : BitVec 16) : SepProp :=
  (0x1230022#64 ↦₁₆ h0) ∗ (0x1230024#64 ↦₁₆ h1) ∗ (0x1230026#64 ↦₁₆ h2) ∗ (0x1230028#64 ↦₁₆ h3) ∗
  (0x123002a#64 ↦₁₆ h4) ∗ (0x123002c#64 ↦₁₆ h5) ∗ (0x123002e#64 ↦₁₆ h6) ∗ (0x1230030#64 ↦₁₆ h7) ∗
  (0x1230032#64 ↦₁₆ h8) ∗ (0x1230034#64 ↦₁₆ h9) ∗ (0x1230036#64 ↦₁₆ h10) ∗ (0x1230038#64 ↦₁₆ h11)

theorem root24_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 : BitVec 8) :
    (0x1230022#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23]) =
      Root24 (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) (c17 ++ c16) (c19 ++ c18) (c21 ++ c20) (c23 ++ c22) := by
  simp only [Root24, ← pointsToBytes2_eq_pointsTo16]
  rw [show [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23] =
    [c0, c1] ++ ([c2, c3] ++ ([c4, c5] ++ ([c6, c7] ++ ([c8, c9] ++ ([c10, c11] ++
      ([c12, c13] ++ ([c14, c15] ++ ([c16, c17] ++ ([c18, c19] ++ ([c20, c21] ++ [c22, c23])))))))))) from rfl]
  simp only [pointsToBytes_append, List.length_cons, List.length_nil, Nat.reduceAdd,
    BitVec.reduceAdd]

/-- The third copied word, whose high halves the compiler widens through 64 bits. -/
theorem rootw2 (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) :
    (BitVec.zeroExtend 64 (c1 ++ c0) ||| BitVec.zeroExtend 64 (c3 ++ c2) <<< 16 |||
      BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.zeroExtend 64 (c5 ++ c4)) |||
        BitVec.setWidth 32 (BitVec.zeroExtend 64 (c7 ++ c6)) <<< 16) <<< 32) =
    c7 ++ c6 ++ c5 ++ c4 ++ c3 ++ c2 ++ c1 ++ c0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  iterate 64 (
    rcases j with _ | j
    · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_append]
      simp)
  omega

abbrev KA24 : List (BitVec 5) := [19#5, 20#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
theorem vargs (s : State) (P : BitVec 64) (m : Nat) (rt : List (BitVec 8)) (hrt : rt.length = 24)
    (v0 v1 v2 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22dc20#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = P)
    (hnext : ∀ s1 : State, s1.pc = 0x22a5f8#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp → s1.readReg64 .lr = 0x22dcb4#64 →
      s1.readReg64 (.gpr 0#5) = s.sp + 40#64 → s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 m →
      s1.readReg64 (.gpr 2#5) = 0x123003a#64 → s1.readReg64 (.gpr 3#5) = 0x123000a#64 →
      s1.readReg64 (.gpr 4#5) = 0x1230022#64 → s1.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 1#5) →
      s1.readReg64 (.gpr 6#5) = s.readReg64 (.gpr 2#5) → s1.readReg64 (.gpr 21#5) = P →
      s1.readReg64 (.gpr 25#5) = s.readReg64 (.gpr 3#5) → s1.readReg64 (.gpr 26#5) = 0x123000a#64 →
      KeepRegsV KA24 s s1 →
      SepWP Harness.Text.textProg target s1
        (((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (0x1230022#64 ↦ₛ rt) ∗ ((s.sp + 16#64) ↦ₛ rt) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (0x1230022#64 ↦ₛ rt) ∗
       ((s.sp + 16#64) ↦₆₄ v0) ∗ ((s.sp + 24#64) ↦₆₄ v1) ∗ ((s.sp + 32#64) ↦₆₄ v2) ∗ F) post := by
  have hcode := vfy24_hasCode
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, rfl⟩ := Fpk24.len24 rt hrt
  rw [root24_eq]
  simp only [Root24]
  wp_sym_steps 37
  rw [Vfy16.rootw c0 c1 c2 c3 c4 c5 c6 c7, Vfy16.rootw c8 c9 c10 c11 c12 c13 c14 c15,
    rootw2 c16 c17 c18 c19 c20 c21 c22 c23]
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [root24_eq, Fpk24.split24 (s.sp + 16#64), pointsToBytes8_eq_pointsTo64,
      pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
      show s.sp + 16#64 + 8#64 = s.sp + 24#64 from by bv_omega,
      show s.sp + 16#64 + 16#64 = s.sp + 32#64 from by bv_omega]
    simp only [Root24, wp_norm]
    ac_rfl
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KA24, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Vfy24
