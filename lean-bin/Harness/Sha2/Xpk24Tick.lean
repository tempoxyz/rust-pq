import Harness.Sha2.Xpk24Code
import Harness.Sha2.Xpk24Math
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Sha2.Xpk24Regs
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.ThashVals16
arm64_proof_prelude

private theorem advance (k : Nat) :
    BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k+1) ∧
    BitVec.ofNat 64 (24 * k) + 24#64 = BitVec.ofNat 64 (24 * (k+1)) ∧ BitVec.ofNat 64 (64 * k) + 64#64 = BitVec.ofNat 64 (64 * (k+1)) ∧
    (BitVec.ofNat 64 (64 * k) - 3264#64) + 64#64 = (BitVec.ofNat 64 (64 * (k+1)) - 3264#64) := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] <;> omega

private theorem branch (k : Nat) (hk : k < 51) :
    ((BitVec.ofNat 64 (64 * (k+1)) - 3264#64) = 0#64) ↔ k+1 = 51 := by
  constructor
  · intro e
    have f : BitVec.ofNat 64 (64*(k+1)) = 3264#64 := by bv_omega
    have := congrArg BitVec.toNat f
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro e; rw [e]; rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem tick (s : State) (sigp : BitVec 64) (len : Nat) (tree : BitVec 64) (kp : BitVec 32) (k : Nat) (hk : k < 51)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220520#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : CopyRegs s sigp len tree kp k)
    (next : ∀ (t : State), t.pc = (if k+1 = 51 then 0x220538#64 else 0x220478#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Regs t sigp len tree kp (k+1) →
      SepWP Harness.Text.textProg target t
      ((((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 62#64) ↦₈ 3#8) ∗
       (((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 63#64) ↦₈ 112#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 63#64) ↦₈ 0#8) ∗ F) post := by
  have hcode := xpk24_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := r
  have ⟨i1,iN,i64,ic⟩ := advance k
  have b := branch k hk
  wp_sym_steps 6
  all_goals
    refine next _ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm,b]
    · simp [wp_norm,hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [wp_norm] <;> first | assumption | rw [BitVec.add_assoc,iN]

end Harness.Sha2.Xpk24
