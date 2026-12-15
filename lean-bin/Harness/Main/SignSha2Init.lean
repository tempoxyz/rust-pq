/- Read all signing constants out of the loaded ELF. -/
import Harness.Main.VerifySha2Init
import Harness.Sha2.Sign16Ok
import Harness.Sha2.Sign24Ok
import Harness.Sha2.Sign32Ok

open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection ProofLib.StdStartup Harness.MemOps

namespace Harness.Main

arm64_proof_prelude

set_option maxRecDepth 100000 in
theorem sconstants16_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0)
    {P : SepProp} (hP : s0.mem ⊨ P) : s0.mem ⊨ Harness.Sha2.Sign16.Constants ∗ P := by
  simp only [Harness.Sha2.Sign16.Constants, Harness.Sha2.SF256.stateMem, ↓reduceIte,
    Harness.Sha2.SF256.KTab, Harness.Adrs.Tables, Harness.Sha2.ThashVals16.Tab2,
    Harness.Sha2.Kg16.Zeros, Harness.Sha2.Kg16.Fifteens, Harness.Sha2.Kg16.Ones,
    Harness.Sha2.Kg16.TreeTyp, Harness.Sha2.Kg16.PairLen, Harness.Sha2.PrfMsg16.ShiftTables,
    Harness.Sha2.Sign16.BitLanes, Harness.Shake.Sign16.TypS, sepConj_assoc]
  rw [ro32Array_eq, ro32Array_eq]
  iterate 14 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 3 refine ro_bytes_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 9 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 2 refine ro_bytes_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  exact hP

set_option maxRecDepth 100000 in
theorem sconstants24_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0)
    {P : SepProp} (hP : s0.mem ⊨ P) : s0.mem ⊨ Harness.Sha2.Sign24.Constants ∗ P := by
  simp only [Harness.Sha2.Sign24.Constants, Harness.Sha2.C512.stateMem, ↓reduceIte,
    Harness.Sha2.SF256.KTab, Harness.Adrs.Tables, Harness.Sha2.ThashVals16.Tab2,
    Harness.Sha2.Kg24.Zeros, Harness.Sha2.Kg24.Fifteens, Harness.Sha2.Kg24.Ones,
    Harness.Sha2.Sign24.BitLanes, Harness.Shake.Sign16.TypS, sepConj_assoc]
  rw [pointsToWords64RO_eq_pointsToBytesRO, pointsToWords64RO_eq_pointsToBytesRO, ro32Array_eq]
  iterate 14 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 3 refine ro_bytes_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 5 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 3 refine ro_bytes_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  exact hP

set_option maxRecDepth 100000 in
theorem sconstants32_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0)
    {P : SepProp} (hP : s0.mem ⊨ P) : s0.mem ⊨ Harness.Sha2.Sign32.Constants ∗ P := by
  simp only [Harness.Sha2.Sign32.Constants, Harness.Sha2.C512.stateMem, ↓reduceIte,
    Harness.Sha2.SF256.KTab, Harness.Adrs.Tables, Harness.Sha2.ThashVals16.Tab2,
    Harness.Sha2.Kg32.Zeros, Harness.Sha2.Kg32.Fifteens, Harness.Sha2.Kg32.Ones,
    Harness.Shake.Sign16.TypS, sepConj_assoc]
  rw [pointsToWords64RO_eq_pointsToBytesRO, pointsToWords64RO_eq_pointsToBytesRO, ro32Array_eq]
  iterate 14 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 3 refine ro_bytes_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 2 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 3 refine ro_bytes_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  exact hP

end Harness.Main
