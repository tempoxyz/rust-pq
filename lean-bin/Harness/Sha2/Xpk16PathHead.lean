import Harness.Sha2.Xpk16Code
import Harness.Sha2.Xpk16Math
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk16Path
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem step_head (s : State) (seed tree q : BitVec 64) (j ti r extra : Nat) (layer : BitVec 32)
    (hj : j+2 < 2^32) (ht : ti < 2^32) (he : 0 < extra) (he32 : extra < 2^32)
    (z0 : BitVec 32) (z1 : BitVec 64) (z2 z3 z4 z5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219048#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (reg : AtLevel s seed tree q j ti r extra)
    (next : ∀ t : State, t.pc = (if ti % 2 = 1 then 0x218f88#64 else 0x219074#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 (.gpr 0#5) = (s.sp + 4496#64) →
      t.readReg64 (.gpr 2#5) = (s.sp + 208#64) →
      Paired t seed tree q j ti r extra →
      SepWP Harness.Text.textProg target t
      (((s.sp + 164#64) ↦₃₂ layer) ∗
       Ad (s.sp + 208#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (ti/2)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 164#64) ↦₃₂ layer) ∗
       Ad (s.sp + 208#64) z0 z1 z2 z3 z4 z5 ∗ F) post := by
  have hcode := xpk16_hasCode
  obtain ⟨x19, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := reg
  have nz : (BitVec.ofNat 64 extra == 0#64) = false := by
    simp only [beq_eq_false_iff_ne,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat]; omega
  have ja := Harness.Shake.Climb16.trunc_ofNat (j+1) (by omega : j+1 < 2^32)
  have tq := Harness.Shake.Climb16.lsr1_64 ti ht
  have tq' := Harness.Shake.Climb16.lsr1_32 ti ht
  have bit := Harness.Shake.Climb16.lsb0 ti
  simp only [Ad,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc] at next ⊢
  wp_sym_steps 11
  all_goals try rw [tq, tq',ja,bit]
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm];try frame_perm
  · by_cases h : ti % 2 = 1 <;> simp [wp_norm,h]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> first | assumption | rfl | (apply BitVec.eq_of_toNat_eq; simp; omega)

end Harness.Sha2.Xpk16
