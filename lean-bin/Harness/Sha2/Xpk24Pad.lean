import Harness.Keep
import Harness.Sha2.Xpk24Code
import Harness.Sha2.Xpk24Math
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Sha2.Xpk24Tick
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.ThashVals16
arm64_proof_prelude

private theorem wherePad (p : BitVec 64) :
    p - 3264#64 + 3311#64 = p + 47#64 := by bv_omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem toPad (s : State) (sigp : BitVec 64) (len : Nat) (tree : BitVec 64) (kp : BitVec 32) (k : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22050c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : CopyRegs s sigp len tree kp k)
    (next : ∀ (t : State), t.pc = 0x234500#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x220520#64 →
      t.readReg64 (.gpr 0#5) = ((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 47#64) →
      t.readReg64 (.gpr 1#5) = 0#64 →
      t.readReg64 (.gpr 2#5) = 15#64 →
      CopyRegs t sigp len tree kp k →
      SepWP Harness.Text.textProg target t
      ((((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 46#64) ↦₈ 128#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 46#64) ↦₈ 0#8) ∗ F) post := by
  have hcode := xpk24_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := r
  wp_sym_steps 5
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm] <;> exact wherePad _
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> assumption

theorem pad (hms : MemsetOk) (s : State) (sigp : BitVec 64) (len : Nat) (tree : BitVec 64) (kp : BitVec 32) (k : Nat) (hk : k < 51)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22050c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : CopyRegs s sigp len tree kp k)
    (next : ∀ (t : State), t.pc = (if k+1 = 51 then 0x220538#64 else 0x220478#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Regs t sigp len tree kp (k+1) →
      SepWP Harness.Text.textProg target t
      ((((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 47#64) ↦ₛ List.replicate 15 0#8) ∗
       (((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 46#64) ↦₈ 128#8) ∗
       (((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 62#64) ↦₈ 3#8) ∗
       (((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 63#64) ↦₈ 112#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion ((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 47#64) 15 ∗
       (((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 46#64) ↦₈ 0#8) ∗
       (((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 63#64) ↦₈ 0#8) ∗ F) post := by
  rw [sepConj_left_comm]
  refine toPad s sigp len tree kp k _ target post hpc hrun hal r ?_
  intro t tp tr ta ts tv tl t0 t1 t2 rc
  rw [sepConj_left_comm]
  refine call_memset hms t ((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 47#64) 0#8 15 (by decide) _ 0x220520#64 target post
    tp tr ta tl t0 ?_ t2 ?_
  · simp [State.readReg32, t1]
  intro u up ur ua us cs _
  have uv := (KeepRegsV.of_calleeSaved (rs := []) (by simp) cs).2.2
  have r' := copy_more rc cs us
  rw [ts] at us
  refine Harness.Sha2.Sched.pre_eq ?_ (tick u sigp len tree kp k hk
    ((((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 47#64) ↦ₛ List.replicate 15 0#8) ∗ (((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 46#64) ↦₈ 128#8) ∗ F) target post up ur ua r' ?_)
  · rw [us]; frame_perm
  intro v vp vr va vs vv rs
  rw [us] at vs ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next v vp vr va vs (vv.trans (uv.trans tv)) rs)
  frame_perm

end Harness.Sha2.Xpk24
