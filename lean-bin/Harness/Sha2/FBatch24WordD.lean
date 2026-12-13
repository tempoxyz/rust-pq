import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch24WordRegisters
import Harness.Sha2.FTreeReverse
import Harness.Sha2.Fpk24View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg24 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk24 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 40000000 in
theorem step3 (s : State) (d : Info) (p : BitVec 64) (j h ti : Nat) (l r : Parts)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222c64#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (rk : R3 s d p j r)
    (next : ∀ (t : State) (v184 v208 v216 : BitVec 64),
      t.pc = 0x222cb8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      R4 t d j r → calleeSavedVRegs t = calleeSavedVRegs s →
      v184 = r.m1 →
      v208 = rev64 r.m0 →
      v216 = rev64 r.m1 →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗
       ((s.sp + 176#64) ↦₆₄ r.m0) ∗
       ((s.sp + 184#64) ↦₆₄ v184) ∗
       ((s.sp + 208#64) ↦₆₄ v208) ∗
       ((s.sp + 216#64) ↦₆₄ v216) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗
       ((s.sp + 176#64) ↦₆₄ r.m0) ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗ F) post := by
  have hcode := fBatch24_hasCode
  obtain ⟨x29, x25, x23, x27, x19, x8, x10, x28, x21⟩ := rk
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z216 => ?_
  refine SepWP.exists_elim fun z208 => ?_
  refine SepWP.exists_elim fun z184 => ?_
  simp only [Fpk24.Parts.bytes,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 21
  refine next _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]
  all_goals try rfl
  all_goals
    clear next hpc hrun hal hcode x29 x25 x23 x27 x19 x8 x10 x28 x21
    first
    | (rw [reverseBytes];try apply congrArg rev64;all_goals first | rfl | bv_slice)
    | bv_slice

end Reduce

end Harness.Sha2.FBatch24
