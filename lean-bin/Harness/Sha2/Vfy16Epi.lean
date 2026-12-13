import Harness.Sha2.Vfy16Code
import Harness.Shake.Vfy16Init
import Harness.Shake.VfyMemcmp
import Harness.Shake.Vfy16Cmp
import Harness.Perm
import Harness.Sha2.SchedLoop
import Harness.Keep
import Harness.Shake.Xmss16Frame
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Shake.Xmss16
arm64_proof_prelude

theorem savedFrame (sp x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64) :
    Saved (sp + 416#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 =
      (((sp + 320#64) ↦₆₄ x29) ∗ ((sp + 328#64) ↦₆₄ x30) ∗ ((sp + 336#64) ↦₆₄ x28) ∗
       ((sp + 344#64) ↦₆₄ x27) ∗ ((sp + 352#64) ↦₆₄ x26) ∗ ((sp + 360#64) ↦₆₄ x25) ∗
       ((sp + 368#64) ↦₆₄ x24) ∗ ((sp + 376#64) ↦₆₄ x23) ∗ ((sp + 384#64) ↦₆₄ x22) ∗
       ((sp + 392#64) ↦₆₄ x21) ∗ ((sp + 400#64) ↦₆₄ x20) ∗ ((sp + 408#64) ↦₆₄ x19)) := by
  simp only [Saved]
  rw [show sp + 416#64 - 96#64 = sp + 320#64 from by bv_omega,
    show sp + 416#64 - 88#64 = sp + 328#64 from by bv_omega,
    show sp + 416#64 - 80#64 = sp + 336#64 from by bv_omega,
    show sp + 416#64 - 72#64 = sp + 344#64 from by bv_omega,
    show sp + 416#64 - 64#64 = sp + 352#64 from by bv_omega,
    show sp + 416#64 - 56#64 = sp + 360#64 from by bv_omega,
    show sp + 416#64 - 48#64 = sp + 368#64 from by bv_omega,
    show sp + 416#64 - 40#64 = sp + 376#64 from by bv_omega,
    show sp + 416#64 - 32#64 = sp + 384#64 from by bv_omega,
    show sp + 416#64 - 24#64 = sp + 392#64 from by bv_omega,
    show sp + 416#64 - 16#64 = sp + 400#64 from by bv_omega,
    show sp + 416#64 - 8#64 = sp + 408#64 from by bv_omega]

theorem vepi (s : State) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233574#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 416#64 →
      s'.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved (s.sp + 416#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Saved (s.sp + 416#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := vfy16_hasCode
  rw [savedFrame]
  wp_sym_steps 8
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [savedFrame]; try ac_rfl
  all_goals simp [wp_norm, hrun]


end Harness.Sha2.Vfy16
