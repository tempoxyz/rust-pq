import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch24WordRegisters
import Harness.Sha2.Fpk24View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg24 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk24 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 40000000 in
theorem step2 (s : State) (d : Info) (p : BitVec 64) (j h ti : Nat) (l r : Parts)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222c04#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (rk : R2 s d p j h l r)
    (next : ∀ (t : State) (v176 v13176 v13184 v13192 : BitVec 64),
      t.pc = 0x222c64#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      R3 t d p j r → calleeSavedVRegs t = calleeSavedVRegs s →
      v176 = r.m0 →
      v13176 = rev64 l.m0 →
      v13184 = rev64 l.m1 →
      v13192 = rev64 (middleWord l r) →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗
       ((s.sp + 192#64) ↦₆₄ rev64 l.m0) ∗
       ((s.sp + 200#64) ↦₆₄ rev64 l.m1) ∗
       ((s.sp + 176#64) ↦₆₄ v176) ∗
       ((s.sp + 13176#64) ↦₆₄ v13176) ∗
       ((s.sp + 13184#64) ↦₆₄ v13184) ∗
       ((s.sp + 13192#64) ↦₆₄ v13192) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗
       ((s.sp + 192#64) ↦₆₄ rev64 l.m0) ∗
       ((s.sp + 200#64) ↦₆₄ rev64 l.m1) ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 13176#64) 8 ∗
       memRegion (s.sp + 13184#64) 8 ∗
       memRegion (s.sp + 13192#64) 8 ∗ F) post := by
  have hcode := fBatch24_hasCode
  obtain ⟨x29, x25, x23, x27, x19, x8, x21, x22, x28, x9, x10⟩ := rk
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z13192 => ?_
  refine SepWP.exists_elim fun z13184 => ?_
  refine SepWP.exists_elim fun z13176 => ?_
  refine SepWP.exists_elim fun z176 => ?_
  simp only [Fpk24.Parts.bytes,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 24
  refine next _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]
  all_goals try rfl
  all_goals
    try simp only [wp_norm]
    clear next hpc hrun hal hcode x29 x25 x23 x27 x19 x8 x21 x22 x28 x9 x10
    try unfold thirdWord
    try unfold middleWord
    try unfold lastWord
    try unfold rev64
    bv_slice

end Reduce

end Harness.Sha2.FBatch24
