import Harness.Sha2.Fpk16Code
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Frame
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


open Harness.Shake.Xmss16 (Saved)

theorem saved_eq (sp x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64) :
    Saved (sp + 3792#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 =
      (((sp + 3696#64) ↦₆₄ x29) ∗ ((sp + 3704#64) ↦₆₄ x30) ∗ ((sp + 3712#64) ↦₆₄ x28) ∗
       ((sp + 3720#64) ↦₆₄ x27) ∗ ((sp + 3728#64) ↦₆₄ x26) ∗ ((sp + 3736#64) ↦₆₄ x25) ∗
       ((sp + 3744#64) ↦₆₄ x24) ∗ ((sp + 3752#64) ↦₆₄ x23) ∗ ((sp + 3760#64) ↦₆₄ x22) ∗
       ((sp + 3768#64) ↦₆₄ x21) ∗ ((sp + 3776#64) ↦₆₄ x20) ∗ ((sp + 3784#64) ↦₆₄ x19)) := by
  simp only [Saved]
  rw [show sp + 3792#64 - 96#64 = sp + 3696#64 from by bv_omega,
    show sp + 3792#64 - 88#64 = sp + 3704#64 from by bv_omega,
    show sp + 3792#64 - 80#64 = sp + 3712#64 from by bv_omega,
    show sp + 3792#64 - 72#64 = sp + 3720#64 from by bv_omega,
    show sp + 3792#64 - 64#64 = sp + 3728#64 from by bv_omega,
    show sp + 3792#64 - 56#64 = sp + 3736#64 from by bv_omega,
    show sp + 3792#64 - 48#64 = sp + 3744#64 from by bv_omega,
    show sp + 3792#64 - 40#64 = sp + 3752#64 from by bv_omega,
    show sp + 3792#64 - 32#64 = sp + 3760#64 from by bv_omega,
    show sp + 3792#64 - 24#64 = sp + 3768#64 from by bv_omega,
    show sp + 3792#64 - 16#64 = sp + 3776#64 from by bv_omega,
    show sp + 3792#64 - 8#64 = sp + 3784#64 from by bv_omega]

/-- The epilogue: close the 3792-byte frame, restore, return. -/
theorem pepi (s : State) (vD x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2173e0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 3792#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → (calleeSavedVRegs s').1 = vD →
      (calleeSavedVRegs s').2 = (calleeSavedVRegs s).2 →
      post s' (Saved (s.sp + 3792#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ ((s.sp + 3680#64) ↦₆₄ vD) ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Saved (s.sp + 3792#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ ((s.sp + 3680#64) ↦₆₄ vD) ∗ F) post := by
  have hcode := fpk16_hasCode
  have hS := saved_eq s.sp x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
  rw [hS]
  wp_sym_steps 9
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hS]; try ac_rfl
  all_goals first | (simp [wp_norm, hrun];done) | rfl

theorem finish (s0 s : State) (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2173e0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hs : s.sp = s0.sp - 3792#64) (hv : (calleeSavedVRegs s).2 = (calleeSavedVRegs s0).2)
    (next : ∀ t : State, t.pc = s0.readReg64 .lr → t.status = .Running →
      t.sp = s0.sp → CalleeSavedPreserved s0 t →
      post t (Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 112#64) ↦₆₄ BitVec.truncate 64 (s0.readVReg128 8#5)) ∗ F)) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) s (Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 112#64) ↦₆₄ BitVec.truncate 64 (s0.readVReg128 8#5)) ∗ F) post := by
  have sp : s.sp + 3792#64 = s0.sp := by rw [hs]; bv_omega
  refine Harness.Sha2.Sched.pre_eq ?_ (pepi s (BitVec.truncate 64 (s0.readVReg128 8#5)) (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) F post hpc hrun hal ?_)
  · rw [sp,show s.sp + 3680#64 = s0.sp - 112#64 by rw [hs];bv_omega]
  intro t tp tr ts t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 td tv
  rw [sp] at ts ⊢
  rw [show s.sp + 3680#64 = s0.sp - 112#64 by rw [hs];bv_omega]
  exact next t tp tr ts ⟨t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, Prod.ext td (tv.trans hv)⟩



end Harness.Sha2.Fpk16
