import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch24Clear
import Harness.Sha2.Fpk24View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg24 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk24 (Parts parts_of thirdWord middleWord lastWord hiHeight)

def R1 (s : State) (d : Info) (p : BitVec 64) (j h : Nat) (l r : Parts) : Prop :=
  s.readReg64 (.gpr 29#5) = 0x200808#64 ∧
      s.readReg64 (.gpr 25#5) = (s.sp + 12512#64) ∧
      s.readReg64 (.gpr 23#5) = (s.sp + 13152#64) ∧
      s.readReg64 (.gpr 27#5) = (iv d).1 ∧
      s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j ∧
      s.readReg64 (.gpr 8#5) = 0#64 ∧
      s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 r.hi ∧
      s.readReg64 (.gpr 22#5) = middleWord l r ∧
      s.readReg64 (.gpr 28#5) = p+26#64 ∧
      s.readReg64 (.gpr 9#5) = BitVec.setWidth 64 (r.m0.extractLsb' 0 8) ∧
      s.readReg64 (.gpr 10#5) = p+2#64 ∧
      s.readReg64 (.gpr 11#5) = p+2#64 ∧
      s.readReg64 (.gpr 14#5) = secondWord d (BitVec.ofNat 32 (h+1))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 40000000 in
theorem step0 (s : State) (d : Info) (p : BitVec 64) (j h ti : Nat) (l r : Parts)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222b0c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (rk : Duo s d p j ti l r)
    (next : ∀ (t : State) (v160 v13152 v13168 : BitVec 64),
      t.pc = 0x222ba8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      R1 t d p j h l r → calleeSavedVRegs t = calleeSavedVRegs s →
      v160 = l.m0 →
      v13152 = firstWord d →
      v13168 = thirdWord (BitVec.ofNat 32 (h+1)) (BitVec.ofNat 32 ti) l →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗
       ((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 136#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 160#64) ↦₆₄ v160) ∗
       ((s.sp + 13152#64) ↦₆₄ v13152) ∗
       ((s.sp + 13168#64) ↦₆₄ v13168) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗
       ((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 136#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 13152#64) 8 ∗
       memRegion (s.sp + 13168#64) 8 ∗ F) post := by
  have hcode := fBatch24_hasCode
  obtain ⟨x29, x25, x23, x27, x19, x28, x26, x24, x20, x21, x22⟩ := rk
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z13168 => ?_
  refine SepWP.exists_elim fun z13152 => ?_
  refine SepWP.exists_elim fun z160 => ?_
  simp only [Fpk24.Parts.bytes,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 39
  refine next _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]
  all_goals try rfl
  all_goals
    try simp only [wp_norm]
    clear next hpc hrun hal hcode x29 x25 x23 x27 x19 x28 x26 x24 x20 x21 x22
    try unfold thirdWord
    try unfold middleWord
    try unfold lastWord
    try unfold rev64
    bv_slice

end Reduce

end Harness.Sha2.FBatch24
