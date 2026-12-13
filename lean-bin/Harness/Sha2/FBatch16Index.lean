import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16Regs
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
import Harness.Sha2.SkBlocks16Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Sha2.SkBlocks16
arm64_proof_prelude

set_option maxHeartbeats 8000000 in
theorem index (s : State) (d : Info) (a m j : Nat) (hj : j < m) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21b108#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Regs s d a m j)
    (next : ∀ t : State, t.pc = 0x21b114#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Index t d a m j → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := fBatch16_hasCode
  obtain ⟨x19, x21, x22, x23, x24, x26, x27, x28, x29⟩ := r
  have sum : BitVec.ofNat 64 a + BitVec.ofNat 64 j = BitVec.ofNat 64 (a+j) := by rw [BitVec.ofNat_add]
  have ok : (BitVec.setWidth 32 (BitVec.ofNat 64 (a+j))).ult
      (BitVec.setWidth 32 (BitVec.ofNat 64 a)) = false := by
    simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_false_iff_not];omega
  wp_sym_steps 3
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | exact sum | rfl
  · simp [wp_norm]

end Harness.Sha2.FBatch16
