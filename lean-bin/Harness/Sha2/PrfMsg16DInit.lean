import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.PrfMsg16Math
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Sha256FromR1
import Harness.Sha2.SchedLoop
import Harness.Sha2.PrfMsg16DRound
import Harness.Sha2.PrfMsg16DSched
import Harness.Sha2.HMsg16Rounds
open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
namespace Harness.Sha2.PrfMsg16.D
arm64_proof_prelude

abbrev addIV (v : Spec.SHA256.State) : Spec.SHA256.State :=
  ((v.1 + 0x6a09e667#32), (v.2.1 + 0xbb67ae85#32), (v.2.2.1 + 0x3c6ef372#32), (v.2.2.2.1 + 0xa54ff53a#32), (v.2.2.2.2.1 + 0x510e527f#32), (v.2.2.2.2.2.1 + 0x9b05688c#32), (v.2.2.2.2.2.2.1 + 0x1f83d9ab#32), (v.2.2.2.2.2.2.2 + 0x5be0cd19#32))

set_option maxHeartbeats 12000000 in
theorem init (s : State) (v : Spec.SHA256.State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215b40#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = 0x200708#64)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 v.1)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 v.2.1)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 v.2.2.1)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 v.2.2.2.1)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 v.2.2.2.2.1)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 v.2.2.2.2.2.1)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 v.2.2.2.2.2.2.1)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 v.2.2.2.2.2.2.2)
    (next : ∀ t : State, t.pc = 0x215bb8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 22#5) = 0x200708#64 →
      t.readReg64 (.gpr 18#5) = (s.sp + 688#64) →
      t.readReg64 (.gpr 14#5) = 0#64 → RegsC t (addIV v) →
      t.readReg64 (.gpr 13#5) = BitVec.setWidth 64 (addIV v).1 →
      t.readReg64 (.gpr 11#5) = BitVec.setWidth 64 (addIV v).2.1 →
      t.readReg64 (.gpr 9#5) = BitVec.setWidth 64 (addIV v).2.2.1 →
      t.readReg64 (.gpr 8#5) = BitVec.setWidth 64 (addIV v).2.2.2.1 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := prfMsg16_hasCode
  wp_sym_steps 30
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm,x22]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> first | rfl | decide
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

end Harness.Sha2.PrfMsg16.D
