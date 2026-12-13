import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32Guard
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 54000000 in
theorem readNodes (s : State) (d : Info) (p : BitVec 64) (j ti : Nat) (l r : Parts) (z176 z184 : BitVec 64)
    (hOut : (s.sp + 9472#64) + (BitVec.ofNat 64 j <<< 6) = p) (hOr : p ||| 2#64 = p + 2#64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2298b8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 ti) (hmem : s.readReg64 (.gpr 16#5) = (s.sp + 9472#64))
    (wk : Work s d j)
    (next : ∀ (t : State) (v176 v184 : BitVec 64), t.pc = 0x234500#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x2299e8#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 14336#64) →
      t.readReg64 (.gpr 1#5) = 0#64 →
      t.readReg64 (.gpr 2#5) = 512#64 →
      Duo t d p j ti l r → calleeSavedVRegs t = calleeSavedVRegs s →
      v176 = BitVec.setWidth 64 r.hi →
      v184 = r.m2 →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       ((s.sp + 176#64) ↦₆₄ v176) ∗
       ((s.sp + 184#64) ↦₆₄ v184) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       ((s.sp + 176#64) ↦₆₄ z176) ∗
       ((s.sp + 184#64) ↦₆₄ z184) ∗ F) post := by
  have hcode := fBatch32_hasCode
  obtain ⟨x29, x20, x24, x22⟩ := wk
  simp only [Fpk32.Parts.bytes,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 76
  refine next _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm,Shake.Fpk16.tr64,Vec.rvbe] <;>
      first | assumption | rfl | (clear next hpc hrun hal hmem x8 hcode x29 x20 x24 x22 hOut hOr;(try unfold middleWord); bv_slice)
  · simp [wp_norm]
  · (try simp only [wp_norm]);clear next hpc hrun hal hmem x8 hcode x29 x20 x24 x22 hOut hOr;bv_slice
  · (try simp only [wp_norm]);clear next hpc hrun hal hmem x8 hcode x29 x20 x24 x22 hOut hOr;bv_slice

end Reduce

end Harness.Sha2.FBatch32
