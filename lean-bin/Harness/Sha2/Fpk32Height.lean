import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Across
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk32Wide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.Forest Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

private theorem shift16 (v : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 16) = v >>> 16 := by bv_slice

def Height (s : State) (d : Args) (j : Nat) : Prop :=
  s.readReg64 (.gpr 20#5) = 0x200808#64 ∧
  s.readReg64 (.gpr 22#5) = (s.sp + 3888#64) ∧
  s.readReg64 (.gpr 26#5) = (s.sp + 4528#64) ∧
  s.readReg64 (.gpr 15#5) = BitVec.ofNat 64 j ∧
  s.readReg64 (.gpr 6#5) = (s.sp + 2488#64) ∧
  s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k

set_option maxHeartbeats 16000000 in
theorem startLevel (s : State) (d : Args) (j : Nat) (z168 z176 z184 : BitVec 64)
    (g : Good d 32) (hj : j < d.a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2250e8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Height s d j)
    (next : ∀ t : State, t.pc = 0x22510c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Rise t d 0 j → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 48#64) ↦₆₄ prefixWord d) ∗
       ((s.sp + 168#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 176#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 48#64) ↦₆₄ prefixWord d) ∗
       ((s.sp + 168#64) ↦₆₄ z168) ∗
       ((s.sp + 176#64) ↦₆₄ z176) ∗
       ((s.sp + 184#64) ↦₆₄ z184) ∗ F) post := by
  have hcode := fpk32_hasCode
  obtain ⟨x20, x22, x26, x15, x6, x28⟩ := r
  have h := g.am
  wp_sym_steps 9
  refine C512.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,Shake.Fpk24.add1,Shake.Fpk24.w32_of (j+1) (by omega),Vec.rvbe,hiHeight,secondWord,shift16]
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm,Shake.Fpk24.add1] <;> first | assumption | rfl
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem testLevel (s : State) (d : Args) (j : Nat)
    (g : Good d 32) (hj : j < d.a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2256c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Rise s d d.k j)
    (next : ∀ t : State, t.pc = (if (j+1)=d.a then 0x2256cc#64 else 0x2250e8#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Height t d (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗ F) post := by
  have hcode := fpk32_hasCode
  obtain ⟨x20, x22, x26, x19, x15, x6, x28⟩ := r
  have h := g.am
  have e : BitVec.ofNat 64 (j+1) = BitVec.ofNat 64 d.a ↔ j+1=d.a := by
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat];omega
  wp_sym_steps 3
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm,e]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> assumption
  · simp [wp_norm]

end Harness.Sha2.Fpk32
