import Harness.Sha2.Fors16Code
import Harness.Sha2.FBatch16Ok
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors16Frame
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Sha512FromFin
import Harness.Sha2.ThashVals16Vec2
import Harness.Alloc.FinishGrowOk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors16
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16 Harness.Sha2.FBatch16
arm64_proof_prelude

theorem reload (s0 s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2169a4#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hk : KeepRegs [25#5, 26#5, 27#5, 28#5] s0 s)
    (next : ∀ sf : State, sf.pc = 0x2169b4#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      (sf.readReg64 .lr = s0.readReg64 .lr ∧ CalleeSavedPreserved s0 sf) → SepWP Harness.Text.textProg target sf
      (Saved s.sp s0 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Saved s.sp s0 ∗ F) post := by
  have hcode := fors16_hasCode
  simp only [Saved,sepConj_assoc] at next ⊢
  wp_sym_steps 4
  refine next _ (by simp [wp_norm]) (by simp [wp_norm,hrun])
    (by unfold State.spAligned at *;simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [wp_norm]
      all_goals first | rfl | exact hk.2.2 | exact hk.2.1 | exact hk.1 _ (by decide))

end Harness.Sha2.Fors16
