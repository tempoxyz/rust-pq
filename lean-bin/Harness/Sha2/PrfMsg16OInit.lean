import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.PrfMsg16Math
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Sha256FromR1
import Harness.Sha2.SchedLoop
import Harness.Sha2.PrfMsg16ORound
import Harness.Sha2.PrfMsg16OSched
import Harness.Sha2.HMsg16Rounds
open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
namespace Harness.Sha2.PrfMsg16.O
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem init (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2159e4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = 0x200708#64)
    (next : ∀ t : State, t.pc = 0x215a2c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 22#5) = 0x200708#64 →
      t.readReg64 (.gpr 9#5) = (s.sp + 432#64) →
      t.readReg64 (.gpr 8#5) = 0#64 → RegsC t HMsg16.st0 →

      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := prfMsg16_hasCode
  wp_sym_steps 18
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm,x22]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> first | rfl | decide

  · simp [wp_norm]

end Harness.Sha2.PrfMsg16.O
