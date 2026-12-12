/- Prologue through the memset of the PRF_msg sponge. -/
import Harness.Shake.Sign32Code
import Harness.Shake.Kg16Frame
import Harness.Shake.Kg24Frame
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Xmss16
open Harness.Shake.Kg16 (lo4)
open Harness.Shake.Kg24 (sw16)

namespace Harness.Shake.Sign32

arm64_proof_prelude

/-- `SK.seed ‖ SK.prf` at `0x1244642`, as the prologue reads it: 32 halfwords. -/
def SK64 (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 : BitVec 16) : SepProp :=
  (0x1244642#64 ↦₁₆ h0) ∗
  (0x1244644#64 ↦₁₆ h1) ∗
  (0x1244646#64 ↦₁₆ h2) ∗
  (0x1244648#64 ↦₁₆ h3) ∗
  (0x124464a#64 ↦₁₆ h4) ∗
  (0x124464c#64 ↦₁₆ h5) ∗
  (0x124464e#64 ↦₁₆ h6) ∗
  (0x1244650#64 ↦₁₆ h7) ∗
  (0x1244652#64 ↦₁₆ h8) ∗
  (0x1244654#64 ↦₁₆ h9) ∗
  (0x1244656#64 ↦₁₆ h10) ∗
  (0x1244658#64 ↦₁₆ h11) ∗
  (0x124465a#64 ↦₁₆ h12) ∗
  (0x124465c#64 ↦₁₆ h13) ∗
  (0x124465e#64 ↦₁₆ h14) ∗
  (0x1244660#64 ↦₁₆ h15) ∗
  (0x1244662#64 ↦₁₆ h16) ∗
  (0x1244664#64 ↦₁₆ h17) ∗
  (0x1244666#64 ↦₁₆ h18) ∗
  (0x1244668#64 ↦₁₆ h19) ∗
  (0x124466a#64 ↦₁₆ h20) ∗
  (0x124466c#64 ↦₁₆ h21) ∗
  (0x124466e#64 ↦₁₆ h22) ∗
  (0x1244670#64 ↦₁₆ h23) ∗
  (0x1244672#64 ↦₁₆ h24) ∗
  (0x1244674#64 ↦₁₆ h25) ∗
  (0x1244676#64 ↦₁₆ h26) ∗
  (0x1244678#64 ↦₁₆ h27) ∗
  (0x124467a#64 ↦₁₆ h28) ∗
  (0x124467c#64 ↦₁₆ h29) ∗
  (0x124467e#64 ↦₁₆ h30) ∗
  (0x1244680#64 ↦₁₆ h31)

/-- What the prologue leaves alone. -/
abbrev KS : List (BitVec 5) := [21#5, 23#5, 25#5, 26#5, 27#5, 29#5]

set_option maxHeartbeats 64000000 in
/-- `0x22f670` to the call of `memset`. -/
theorem spro (s : State) (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 : BitVec 16)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f670#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x234500#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 1056#64 → s1.readReg64 .lr = 0x22f7c0#64 →
      s1.readReg64 (.gpr 0#5) = s.sp - 544#64 →
      (s1.readReg32 (.gpr 1#5)).truncate 8 = 0#8 → s1.readReg64 (.gpr 2#5) = 208#64 →
      s1.readReg64 (.gpr 19#5) = s.sp - 544#64 →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 3#5) →
      s1.readReg64 (.gpr 22#5) = s.readReg64 (.gpr 2#5) →
      s1.readReg64 (.gpr 24#5) = s.readReg64 (.gpr 0#5) →
      s1.readReg64 (.gpr 28#5) = s.readReg64 (.gpr 1#5) → KeepRegsV KS s s1 →
      SepWP Harness.Text.textProg target s1
        (Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
          (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 928#64) ↦₆₄ lo4 h0 h1 h2 h3) ∗
       ((s.sp - 920#64) ↦₆₄ lo4 h4 h5 h6 h7) ∗
       ((s.sp - 912#64) ↦₆₄ lo4 h8 h9 h10 h11) ∗
       ((s.sp - 904#64) ↦₆₄ lo4 h12 h13 h14 h15) ∗
       ((s.sp - 896#64) ↦₆₄ lo4 h16 h17 h18 h19) ∗
       ((s.sp - 888#64) ↦₆₄ lo4 h20 h21 h22 h23) ∗
       ((s.sp - 880#64) ↦₆₄ lo4 h24 h25 h26 h27) ∗
       ((s.sp - 872#64) ↦₆₄ lo4 h28 h29 h30 h31) ∗ SK64 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 96#64) ↦₆₄ w0) ∗
       ((s.sp - 88#64) ↦₆₄ w1) ∗
       ((s.sp - 80#64) ↦₆₄ w2) ∗
       ((s.sp - 72#64) ↦₆₄ w3) ∗
       ((s.sp - 64#64) ↦₆₄ w4) ∗
       ((s.sp - 56#64) ↦₆₄ w5) ∗
       ((s.sp - 48#64) ↦₆₄ w6) ∗
       ((s.sp - 40#64) ↦₆₄ w7) ∗
       ((s.sp - 32#64) ↦₆₄ w8) ∗
       ((s.sp - 24#64) ↦₆₄ w9) ∗
       ((s.sp - 16#64) ↦₆₄ w10) ∗
       ((s.sp - 8#64) ↦₆₄ w11) ∗
       ((s.sp - 928#64) ↦₆₄ v0) ∗
       ((s.sp - 920#64) ↦₆₄ v1) ∗
       ((s.sp - 912#64) ↦₆₄ v2) ∗
       ((s.sp - 904#64) ↦₆₄ v3) ∗
       ((s.sp - 896#64) ↦₆₄ v4) ∗
       ((s.sp - 888#64) ↦₆₄ v5) ∗
       ((s.sp - 880#64) ↦₆₄ v6) ∗
       ((s.sp - 872#64) ↦₆₄ v7) ∗ SK64 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 ∗ F) post := by
  have hcode := sign32_hasCode
  simp only [SK64]
  wp_sym_steps 84
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, Saved, SK64, lo4, sepConj_assoc]
    try simp only [sw16]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KS, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Sign32
