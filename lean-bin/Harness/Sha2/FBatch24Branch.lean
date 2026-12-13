import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch24Pass
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxHeartbeats 8000000 in
theorem branch (s : State) (d : Info) (z m : Nat) (hz : z ≤ 7)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222898#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = (s.sp + 224#64))
    (x24 : s.readReg64 (.gpr 24#5) = d.seed)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 m)
    (next : ∀ t : State, t.pc = (if z = 0 then 0x2228c4#64 else 0x2228a8#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = 3#64 →
      t.readReg64 (.gpr 20#5) = (s.sp + 224#64) →
      t.readReg64 (.gpr 24#5) = d.seed →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 m → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 88#64) ↦₆₄ d.ap) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 88#64) ↦₆₄ d.ap) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗ F) post := by
  have hcode := fBatch24_hasCode
  have zero : BitVec.setWidth 64 (BitVec.ofNat 32 z) = 0#64 ↔ z = 0 := by
    simp only [← BitVec.toNat_inj,BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm,zero]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm,x20]
  · simp [wp_norm,x24]
  · simp [wp_norm,x28]
  · simp [wp_norm]

end Harness.Sha2.FBatch24
