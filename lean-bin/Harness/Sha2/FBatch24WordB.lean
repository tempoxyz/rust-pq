import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch24WordRegisters
import Harness.Sha2.FBatch24WordA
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
theorem step1 (s : State) (d : Info) (p : BitVec 64) (j h ti : Nat) (l r : Parts)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222ba8#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (rk : R1 s d p j h l r)
    (next : ∀ (t : State) (v168 v192 v200 v13160 : BitVec 64),
      t.pc = 0x222c04#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      R2 t d p j h l r → calleeSavedVRegs t = calleeSavedVRegs s →
      v168 = l.m1 →
      v192 = rev64 l.m0 →
      v200 = rev64 l.m1 →
      v13160 = secondWord d (BitVec.ofNat 32 (h+1)) →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 160#64) ↦₆₄ l.m0) ∗
       ((s.sp + 168#64) ↦₆₄ v168) ∗
       ((s.sp + 192#64) ↦₆₄ v192) ∗
       ((s.sp + 200#64) ↦₆₄ v200) ∗
       ((s.sp + 13160#64) ↦₆₄ v13160) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 160#64) ↦₆₄ l.m0) ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 192#64) 8 ∗
       memRegion (s.sp + 200#64) 8 ∗
       memRegion (s.sp + 13160#64) 8 ∗ F) post := by
  have hcode := fBatch24_hasCode
  obtain ⟨x29, x25, x23, x27, x19, x8, x21, x22, x28, x9, x10, x11, x14⟩ := rk
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z13160 => ?_
  refine SepWP.exists_elim fun z200 => ?_
  refine SepWP.exists_elim fun z192 => ?_
  refine SepWP.exists_elim fun z168 => ?_
  simp only [Fpk24.Parts.bytes,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 23
  refine next _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]
  all_goals try rfl
  all_goals
    clear next hpc hrun hal hcode x29 x25 x23 x27 x19 x8 x21 x22 x28 x9 x10 x11 x14
    first
    | (rw [reverseBytes];try apply congrArg rev64;all_goals first | rfl | bv_slice)
    | bv_slice

end Reduce

end Harness.Sha2.FBatch24
