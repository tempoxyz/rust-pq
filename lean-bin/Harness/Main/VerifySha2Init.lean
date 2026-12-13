/- The two initial hash states, address shuffles, round constants and
domain-separation words are read from the loaded image, not supplied by the caller. -/
import Harness.Main.StepsSha2Wide
import Harness.Main.StepsSha2_16
import Harness.Main.Verify128f
import Harness.Sha2.Vfy16Ok
import Harness.Sha2.Vfy24Ok
import Harness.Sha2.Vfy32Ok
open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection ProofLib.StdStartup Harness.MemOps

namespace Harness.Main

arm64_proof_prelude

set_option maxRecDepth 100000 in
theorem vconstants16_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0)
    {P : SepProp} (hP : s0.mem ⊨ P) : s0.mem ⊨ Harness.Sha2.Vfy16.Constants ∗ P := by
  simp only [Harness.Sha2.Vfy16.Constants, Harness.Sha2.SF256.stateMem, ↓reduceIte,
    Harness.Sha2.SF256.KTab, Harness.Adrs.Tables, Harness.Sha2.ThashVals16.Tab2,
    Harness.Sha2.Kg16.Fifteens,
    Harness.Sha2.Kg16.TreeTyp, Harness.Sha2.Kg16.PairLen, Harness.Shake.Vfy16.ForsTyp, sepConj_assoc]
  rw [ro32Array_eq,ro32Array_eq]
  iterate 2 refine ro_bytes_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 14 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  refine ro_bytes_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 3 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  exact hP

set_option maxRecDepth 100000 in
theorem vconstants24_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0)
    {P : SepProp} (hP : s0.mem ⊨ P) : s0.mem ⊨ Harness.Sha2.Vfy24.Constants ∗ P := by
  simp only [Harness.Sha2.Vfy24.Constants, Harness.Sha2.C512.stateMem, ↓reduceIte,
    Harness.Sha2.SF256.KTab, Harness.Adrs.Tables, Harness.Sha2.ThashVals16.Tab2,
    Harness.Sha2.Kg24.Fifteens, Harness.Shake.Vfy16.ForsTyp, sepConj_assoc]
  rw [pointsToWords64RO_eq_pointsToBytesRO,pointsToWords64RO_eq_pointsToBytesRO,ro32Array_eq]
  iterate 3 refine ro_bytes_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 14 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  refine ro_bytes_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 1 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  exact hP

set_option maxRecDepth 100000 in
theorem vconstants32_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0)
    {P : SepProp} (hP : s0.mem ⊨ P) : s0.mem ⊨ Harness.Sha2.Vfy32.Constants ∗ P := by
  simp only [Harness.Sha2.Vfy32.Constants, Harness.Sha2.C512.stateMem, ↓reduceIte,
    Harness.Sha2.SF256.KTab, Harness.Adrs.Tables, Harness.Sha2.ThashVals16.Tab2,
    Harness.Sha2.Kg32.Fifteens, Harness.Shake.Vfy16.ForsTyp, sepConj_assoc]
  rw [pointsToWords64RO_eq_pointsToBytesRO,pointsToWords64RO_eq_pointsToBytesRO,ro32Array_eq]
  iterate 3 refine ro_bytes_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 14 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  refine ro_bytes_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 1 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  exact hP

end Harness.Main
