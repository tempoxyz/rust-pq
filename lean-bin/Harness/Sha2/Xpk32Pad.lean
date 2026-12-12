import Harness.Sha2.Xpk32Code
import Harness.Sha2.Xpk32Math
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Sha2.Xpk32Tick
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.ThashVals16
arm64_proof_prelude

theorem pad (_hms : MemsetOk) (s : State) (sigp : BitVec 64) (len : Nat) (tree : BitVec 64) (kp : BitVec 32) (k : Nat) (hk : k < 67)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227568#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : CopyRegs s sigp len tree kp k)
    (next : ∀ (t : State), t.pc = (if k+1 = 67 then 0x2275ac#64 else 0x2274bc#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Regs t sigp len tree kp (k+1) →
      SepWP Harness.Text.textProg target t
      ((((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 54#64) ↦₈ 128#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 55#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 56#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 57#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 58#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 59#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 60#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 61#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 62#64) ↦₈ 3#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 63#64) ↦₈ 176#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 54#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 55#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 56#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 57#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 58#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 59#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 60#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 61#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 63#64) ↦₈ 0#8) ∗ F) post :=
  tick s sigp len tree kp k hk F target post hpc hrun hal r next

end Harness.Sha2.Xpk32
