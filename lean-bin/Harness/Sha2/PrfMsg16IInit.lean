import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.PrfMsg16Math
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Sha256FromR1
import Harness.Sha2.SchedLoop
import Harness.Sha2.PrfMsg16IRound
import Harness.Sha2.PrfMsg16ISched
import Harness.Sha2.HMsg16Rounds
open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
namespace Harness.Sha2.PrfMsg16.I
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem init (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215740#64) (hrun : s.status = .Running) (hal : s.spAligned = true)

    (next : ∀ t : State, t.pc = 0x215790#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 22#5) = 0x200708#64 →
      t.readReg64 (.gpr 19#5) = (s.sp + 176#64) →
      t.readReg64 (.gpr 23#5) = 0#64 → RegsC t HMsg16.st0 →

      KeepRegsV [0#5, 1#5, 2#5, 3#5, 4#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 20#5] s t →
      SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := prfMsg16_hasCode
  wp_sym_steps 20
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> first | rfl | decide

  refine ⟨fun r h => ?_,trivial,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]

end Harness.Sha2.PrfMsg16.I
