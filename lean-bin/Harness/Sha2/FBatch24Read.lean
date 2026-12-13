import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch24Guard
import Harness.Sha2.Fpk24View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg24 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk24 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 54000000 in
theorem readNodes (s : State) (d : Info) (p : BitVec 64) (j ti : Nat) (l r : Parts)
    (hOut : (s.sp + 9440#64) + (BitVec.ofNat 64 j * 48#64) = p)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222a70#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 ti) (hmem : s.readReg64 (.gpr 15#5) = (s.sp + 9440#64))
    (wk : Work s d j)
    (next : ∀ (t : State) , t.pc = 0x234500#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x222b0c#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 13280#64) →
      t.readReg64 (.gpr 1#5) = 0#64 →
      t.readReg64 (.gpr 2#5) = 512#64 →
      Duo t d p j ti l r → calleeSavedVRegs t = calleeSavedVRegs s →

      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗ F) post := by
  have hcode := fBatch24_hasCode
  obtain ⟨x29, x25, x23, x27, x19⟩ := wk
  simp only [Fpk24.Parts.bytes,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 39
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm,Shake.Fpk16.tr64,Vec.rvbe] <;>
      first | assumption | rfl | (clear next hpc hrun hal hmem x8 hcode x29 x25 x23 x27 x19 hOut;(try unfold middleWord); bv_slice)
  · simp [wp_norm]


end Reduce

end Harness.Sha2.FBatch24
