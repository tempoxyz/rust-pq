import Harness.Sha2.SeedCtx32Code
import Harness.Shake.Xmss16Frame
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.SeedCtx32

arm64_proof_prelude

open Harness.Shake.Xmss16

theorem epi (s : State) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224a50#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 576#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved (s.sp + 576#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Saved (s.sp + 576#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := seedCtx_hasCode
  have hS : Saved (s.sp + 576#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 =
      (((s.sp + 480#64) ↦₆₄ x29) ∗ ((s.sp + 488#64) ↦₆₄ x30) ∗ ((s.sp + 496#64) ↦₆₄ x28) ∗ ((s.sp + 504#64) ↦₆₄ x27) ∗ ((s.sp + 512#64) ↦₆₄ x26) ∗ ((s.sp + 520#64) ↦₆₄ x25) ∗ ((s.sp + 528#64) ↦₆₄ x24) ∗ ((s.sp + 536#64) ↦₆₄ x23) ∗ ((s.sp + 544#64) ↦₆₄ x22) ∗ ((s.sp + 552#64) ↦₆₄ x21) ∗ ((s.sp + 560#64) ↦₆₄ x20) ∗ ((s.sp + 568#64) ↦₆₄ x19)) := by
    simp only [Saved]
    rw [show s.sp + 576#64 - 96#64 = s.sp + 480#64 from by bv_omega, show s.sp + 576#64 - 88#64 = s.sp + 488#64 from by bv_omega, show s.sp + 576#64 - 80#64 = s.sp + 496#64 from by bv_omega, show s.sp + 576#64 - 72#64 = s.sp + 504#64 from by bv_omega, show s.sp + 576#64 - 64#64 = s.sp + 512#64 from by bv_omega, show s.sp + 576#64 - 56#64 = s.sp + 520#64 from by bv_omega, show s.sp + 576#64 - 48#64 = s.sp + 528#64 from by bv_omega, show s.sp + 576#64 - 40#64 = s.sp + 536#64 from by bv_omega, show s.sp + 576#64 - 32#64 = s.sp + 544#64 from by bv_omega, show s.sp + 576#64 - 24#64 = s.sp + 552#64 from by bv_omega, show s.sp + 576#64 - 16#64 = s.sp + 560#64 from by bv_omega, show s.sp + 576#64 - 8#64 = s.sp + 568#64 from by bv_omega]
  rw [hS]
  wp_sym_steps 8
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hS]; try ac_rfl
  all_goals simp [wp_norm, hrun]


end Harness.Sha2.SeedCtx32
