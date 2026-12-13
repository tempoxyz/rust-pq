import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Read
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk24Wide
import Harness.Shake.Xpk16Climb
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.Forest Harness.Adrs Harness.Sha2.Kg24 Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem testIndex (s : State) (out : BitVec 64) (ti : Nat) (a b : Parts) (z216 : BitVec 64)
    (ht : ti < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e52c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Duo s out ti a b)
    (next : ∀ t : State, t.pc = (if ti%2=1 then 0x21e554#64 else 0x21e530#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Duo t out ti a b → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 216#64) ↦₆₄ z216) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 216#64) ↦₆₄ z216) ∗ F) post := by
  have hcode := fpk24_hasCode
  obtain ⟨x24, x22, x26, x25, x10, x29, x20, x27, x8, x9, x14, x12, x13⟩ := r
  wp_sym_steps 1
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · have bit : (BitVec.ofNat 64 ti)[0] = decide (ti%2=1) := Shake.Climb16.lsb0 ti
    simp [wp_norm,Shake.Fpk24.w64_of32 ti ht,bit]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> assumption
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem takeOdd (s : State) (out : BitVec 64) (ti : Nat) (a b : Parts) (z216 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e554#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Duo s out ti a b)
    (next : ∀ t : State, t.pc = 0x21e564#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Pair t out ti a b → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 216#64) ↦₆₄ b.hi.setWidth 64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 216#64) ↦₆₄ z216) ∗ F) post := by
  have hcode := fpk24_hasCode
  obtain ⟨x24, x22, x26, x25, x10, x29, x20, x27, x8, x9, x14, x12, x13⟩ := r
  wp_sym_steps 4
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> assumption
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem takeEven (s : State) (out : BitVec 64) (ti : Nat) (a b : Parts) (z216 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e530#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Duo s out ti a b)
    (next : ∀ t : State, t.pc = 0x21e564#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Pair t out ti b a → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 216#64) ↦₆₄ a.hi.setWidth 64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 216#64) ↦₆₄ z216) ∗ F) post := by
  have hcode := fpk24_hasCode
  obtain ⟨x24, x22, x26, x25, x10, x29, x20, x27, x8, x9, x14, x12, x13⟩ := r
  wp_sym_steps 9
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> assumption
  · simp [wp_norm]


end Harness.Sha2.Fpk24
