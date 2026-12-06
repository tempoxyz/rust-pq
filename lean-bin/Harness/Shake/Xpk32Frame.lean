/-
`xmss_pk_from_sig::<32>`'s frame: the epilogue (`0x22d608`), the copy of the root to `out`
(`0x22d5f8`).
-/
import Harness.Shake.Xpk32Climb
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32
open Harness.Shake.Xmss16 (Saved)

namespace Harness.Shake.Xpk32

arm64_proof_prelude

/-- The epilogue: close the frame, restore, return. -/
theorem pepi (s : State) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d608#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 960#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := xpk32_hasCode
  have hS : Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 =
      (((s.sp + 864#64) ↦₆₄ x29) ∗ ((s.sp + 872#64) ↦₆₄ x30) ∗ ((s.sp + 880#64) ↦₆₄ x28) ∗
       ((s.sp + 888#64) ↦₆₄ x27) ∗ ((s.sp + 896#64) ↦₆₄ x26) ∗ ((s.sp + 904#64) ↦₆₄ x25) ∗
       ((s.sp + 912#64) ↦₆₄ x24) ∗ ((s.sp + 920#64) ↦₆₄ x23) ∗ ((s.sp + 928#64) ↦₆₄ x22) ∗
       ((s.sp + 936#64) ↦₆₄ x21) ∗ ((s.sp + 944#64) ↦₆₄ x20) ∗ ((s.sp + 952#64) ↦₆₄ x19)) := by
    simp only [Saved, sepConj_assoc]
    rw [show s.sp + 960#64 - 96#64 = s.sp + 864#64 from by bv_omega,
      show s.sp + 960#64 - 88#64 = s.sp + 872#64 from by bv_omega,
      show s.sp + 960#64 - 80#64 = s.sp + 880#64 from by bv_omega,
      show s.sp + 960#64 - 72#64 = s.sp + 888#64 from by bv_omega,
      show s.sp + 960#64 - 64#64 = s.sp + 896#64 from by bv_omega,
      show s.sp + 960#64 - 56#64 = s.sp + 904#64 from by bv_omega,
      show s.sp + 960#64 - 48#64 = s.sp + 912#64 from by bv_omega,
      show s.sp + 960#64 - 40#64 = s.sp + 920#64 from by bv_omega,
      show s.sp + 960#64 - 32#64 = s.sp + 928#64 from by bv_omega,
      show s.sp + 960#64 - 24#64 = s.sp + 936#64 from by bv_omega,
      show s.sp + 960#64 - 16#64 = s.sp + 944#64 from by bv_omega,
      show s.sp + 960#64 - 8#64 = s.sp + 952#64 from by bv_omega]
  rw [hS]
  wp_sym_steps 8
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hS]; try ac_rfl
  all_goals simp [wp_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- `0x22d5f8`: the root copied to `out = [sp + 16]`, then the epilogue. -/
theorem xexit (hmc : MemcpyOk) (s : State) (out : BitVec 64) (node : List (BitVec 8))
    (hnode : node.length = 32) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d5f8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 960#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        ((out ↦ₛ node) ∗ ((s.sp + 352#64) ↦ₛ node) ∗ ((s.sp + 16#64) ↦₆₄ out) ∗ F))) :
    SepWP Harness.Text.textProg x30 s
      (memRegion out 32 ∗ ((s.sp + 352#64) ↦ₛ node) ∗ ((s.sp + 16#64) ↦₆₄ out) ∗
       Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := xpk32_hasCode
  wp_sym_steps 4
  rw [← hnode]
  refine call_memcpy hmc _ out (s.sp + 352#64) node (by omega)
    (((s.sp + 16#64) ↦₆₄ out) ∗ Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F)
    0x22d608#64 x30 post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hnode]) ?_
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← hspf]
  refine sepWP_of_pre_eq ?_ (pepi sf x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
    ((out ↦ₛ node) ∗ ((sf.sp + 352#64) ↦ₛ node) ∗ ((sf.sp + 16#64) ↦₆₄ out) ∗ F) post hpcf hrunf half ?_)
  · ac_rfl
  intro s' hpc' hrun' hsp' e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 ev
  rw [hspf] at hsp' ⊢
  exact hnext s' hpc' hrun' hsp' e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 (ev.trans cv)

end Harness.Shake.Xpk32
