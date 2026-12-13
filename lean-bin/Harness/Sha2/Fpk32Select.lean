import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Read
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk32Wide
import Harness.Shake.Xpk16Climb
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.Forest Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem testIndex (s : State) (out : BitVec 64) (ti : Nat) (a b : Parts) (z208 z216 z224 : BitVec 64)
    (ht : ti < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x225370#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Duo s out ti a b)
    (next : ∀ t : State, t.pc = (if ti%2=1 then 0x22539c#64 else 0x225374#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Duo t out ti a b → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 208#64) ↦₆₄ z208) ∗
       ((s.sp + 216#64) ↦₆₄ z216) ∗
       ((s.sp + 224#64) ↦₆₄ z224) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 208#64) ↦₆₄ z208) ∗
       ((s.sp + 216#64) ↦₆₄ z216) ∗
       ((s.sp + 224#64) ↦₆₄ z224) ∗ F) post := by
  have hcode := fpk32_hasCode
  obtain ⟨x20, x22, x26, x29, x11, x7, x24, x28, x21, x8, x10, x9, x15, x13, x14⟩ := r
  wp_sym_steps 1
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · have bit : (BitVec.ofNat 64 ti)[0] = decide (ti%2=1) := Shake.Climb16.lsb0 ti
    simp [wp_norm,Shake.Fpk24.w64_of32 ti ht,bit]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> assumption
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem takeOdd (s : State) (out : BitVec 64) (ti : Nat) (a b : Parts) (z208 z216 z224 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22539c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Duo s out ti a b)
    (next : ∀ t : State, t.pc = 0x2253b0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Pair t out ti a b → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 208#64) ↦₆₄ b.m1) ∗
       ((s.sp + 216#64) ↦₆₄ b.m2) ∗
       ((s.sp + 224#64) ↦₆₄ b.hi.setWidth 64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 208#64) ↦₆₄ z208) ∗
       ((s.sp + 216#64) ↦₆₄ z216) ∗
       ((s.sp + 224#64) ↦₆₄ z224) ∗ F) post := by
  have hcode := fpk32_hasCode
  obtain ⟨x20, x22, x26, x29, x11, x7, x24, x28, x21, x8, x10, x9, x15, x13, x14⟩ := r
  wp_sym_steps 5
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> assumption
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem takeEven (s : State) (out : BitVec 64) (ti : Nat) (a b : Parts) (z208 z216 z224 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x225374#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Duo s out ti a b)
    (next : ∀ t : State, t.pc = 0x2253b0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Pair t out ti b a → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 208#64) ↦₆₄ a.m1) ∗
       ((s.sp + 216#64) ↦₆₄ a.m2) ∗
       ((s.sp + 224#64) ↦₆₄ a.hi.setWidth 64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 208#64) ↦₆₄ z208) ∗
       ((s.sp + 216#64) ↦₆₄ z216) ∗
       ((s.sp + 224#64) ↦₆₄ z224) ∗ F) post := by
  have hcode := fpk32_hasCode
  obtain ⟨x20, x22, x26, x29, x11, x7, x24, x28, x21, x8, x10, x9, x15, x13, x14⟩ := r
  wp_sym_steps 10
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> assumption
  · simp [wp_norm]


end Harness.Sha2.Fpk32
