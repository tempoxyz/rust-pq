import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32WordRegisters
import Harness.Sha2.FTreeReverse
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 40000000 in
theorem step3 (s : State) (d : Info) (p : BitVec 64) (j h ti : Nat) (l r : Parts)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229b44#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (rk : R3 s d p j r)
    (next : ∀ (t : State) (v216 v240 v248 : BitVec 64),
      t.pc = 0x229b98#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      R4 t d j r → calleeSavedVRegs t = calleeSavedVRegs s →
      v216 = r.m1 →
      v240 = rev64 r.m0 →
      v248 = rev64 r.m1 →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       ((s.sp + 208#64) ↦₆₄ r.m0) ∗
       ((s.sp + 216#64) ↦₆₄ v216) ∗
       ((s.sp + 240#64) ↦₆₄ v240) ∗
       ((s.sp + 248#64) ↦₆₄ v248) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       ((s.sp + 208#64) ↦₆₄ r.m0) ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗ F) post := by
  have hcode := fBatch32_hasCode
  obtain ⟨x29, x20, x24, x22, x8, x10, x9⟩ := rk
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z248 => ?_
  refine SepWP.exists_elim fun z240 => ?_
  refine SepWP.exists_elim fun z216 => ?_
  simp only [Fpk32.Parts.bytes,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 21
  refine next _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]
  all_goals try rfl
  all_goals
    clear next hpc hrun hal hcode x29 x20 x24 x22 x8 x10 x9
    first
    | (rw [reverseBytes];try apply congrArg rev64;all_goals first | rfl | bv_slice)
    | bv_slice

end Reduce

end Harness.Sha2.FBatch32
