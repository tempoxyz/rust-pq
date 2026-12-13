import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32Clear
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

def R1 (s : State) (d : Info) (p : BitVec 64) (j h : Nat) (l r : Parts) : Prop :=
  s.readReg64 (.gpr 29#5) = 0x200808#64 ∧
      s.readReg64 (.gpr 20#5) = (s.sp + 13568#64) ∧
      s.readReg64 (.gpr 24#5) = (s.sp + 14208#64) ∧
      s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 j ∧
      s.readReg64 (.gpr 8#5) = 0#64 ∧
      s.readReg64 (.gpr 19#5) = p ∧
      s.readReg64 (.gpr 26#5) = l.m2 ∧
      s.readReg64 (.gpr 27#5) = middleWord l r ∧
      s.readReg64 (.gpr 12#5) = secondWord d (BitVec.ofNat 32 (h+1)) ∧
      s.readReg64 (.gpr 25#5) = p+2#64

set_option maxRecDepth 26000 in
set_option maxHeartbeats 40000000 in
theorem step0 (s : State) (d : Info) (p : BitVec 64) (j h ti : Nat) (l r : Parts) (hOr : p ||| 2#64 = p+2#64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2299e8#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (rk : Duo s d p j ti l r)
    (next : ∀ (t : State) (v192 v14208 v14224 : BitVec 64),
      t.pc = 0x229a78#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      R1 t d p j h l r → calleeSavedVRegs t = calleeSavedVRegs s →
      v192 = l.m0 →
      v14208 = firstWord d →
      v14224 = thirdWord (BitVec.ofNat 32 (h+1)) (BitVec.ofNat 32 ti) l →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 192#64) ↦₆₄ v192) ∗
       ((s.sp + 14208#64) ↦₆₄ v14208) ∗
       ((s.sp + 14224#64) ↦₆₄ v14224) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 192#64) 8 ∗
       memRegion (s.sp + 14208#64) 8 ∗
       memRegion (s.sp + 14224#64) 8 ∗ F) post := by
  have hcode := fBatch32_hasCode
  obtain ⟨x29, x20, x24, x22, x19, x23, x21, x28, x26, x27, x25⟩ := rk
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z14224 => ?_
  refine SepWP.exists_elim fun z14208 => ?_
  refine SepWP.exists_elim fun z192 => ?_
  simp only [Fpk32.Parts.bytes,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 36
  refine next _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]
  all_goals try rfl
  all_goals
    try simp only [wp_norm]
    clear next hpc hrun hal hcode x29 x20 x24 x22 x19 x23 x21 x28 x26 x27 x25 hOr
    try unfold thirdWord
    try unfold middleWord
    try unfold lastWord
    try unfold rev64
    bv_slice

end Reduce

end Harness.Sha2.FBatch32
