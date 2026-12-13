import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32WordRegisters
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 40000000 in
theorem step2 (s : State) (d : Info) (p : BitVec 64) (j h ti : Nat) (l r : Parts)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229ad4#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (rk : R2 s d p j h l r)
    (next : ∀ (t : State) (v208 v14232 v14240 v14248 v14256 : BitVec 64),
      t.pc = 0x229b44#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      R3 t d p j r → calleeSavedVRegs t = calleeSavedVRegs s →
      v208 = r.m0 →
      v14232 = rev64 l.m0 →
      v14240 = rev64 l.m1 →
      v14248 = rev64 l.m2 →
      v14256 = rev64 (middleWord l r) →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       ((s.sp + 224#64) ↦₆₄ rev64 l.m0) ∗
       ((s.sp + 232#64) ↦₆₄ rev64 l.m1) ∗
       ((s.sp + 208#64) ↦₆₄ v208) ∗
       ((s.sp + 14232#64) ↦₆₄ v14232) ∗
       ((s.sp + 14240#64) ↦₆₄ v14240) ∗
       ((s.sp + 14248#64) ↦₆₄ v14248) ∗
       ((s.sp + 14256#64) ↦₆₄ v14256) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       ((s.sp + 224#64) ↦₆₄ rev64 l.m0) ∗
       ((s.sp + 232#64) ↦₆₄ rev64 l.m1) ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 14232#64) 8 ∗
       memRegion (s.sp + 14240#64) 8 ∗
       memRegion (s.sp + 14248#64) 8 ∗
       memRegion (s.sp + 14256#64) 8 ∗ F) post := by
  have hcode := fBatch32_hasCode
  obtain ⟨x29, x20, x24, x22, x8, x19, x26, x27, x9⟩ := rk
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z14256 => ?_
  refine SepWP.exists_elim fun z14248 => ?_
  refine SepWP.exists_elim fun z14240 => ?_
  refine SepWP.exists_elim fun z14232 => ?_
  refine SepWP.exists_elim fun z208 => ?_
  simp only [Fpk32.Parts.bytes,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 28
  refine next _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]
  all_goals try rfl
  all_goals
    try simp only [wp_norm]
    clear next hpc hrun hal hcode x29 x20 x24 x22 x8 x19 x26 x27 x9
    try unfold thirdWord
    try unfold middleWord
    try unfold lastWord
    try unfold rev64
    bv_slice

end Reduce

end Harness.Sha2.FBatch32
