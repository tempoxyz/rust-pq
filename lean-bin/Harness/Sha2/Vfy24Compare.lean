import Harness.Sha2.Vfy24Code
import Harness.Shake.Vfy16Init
import Harness.Shake.VfyMemcmp
import Harness.Shake.Vfy16Cmp
import Harness.Perm
import Harness.Sha2.SchedLoop
import Harness.Keep
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs
arm64_proof_prelude

def RootBuf (sp : BitVec 64) (root : List (BitVec 8)) : SepProp :=
  ((sp + 56#64) ↦ₛ root)

theorem compareRoot (hmc : MemcmpOk) (s : State) (node root : List (BitVec 8))
    (hnode : node.length = 24) (hroot : root.length = 24)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233c30#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x2338f0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 0#5) = (if node = root then 1#64 else 0#64) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 256#64) ↦ₛ node) ∗
       RootBuf s.sp root ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 256#64) ↦ₛ node) ∗
       RootBuf s.sp root ∗ F) post := by
  unfold RootBuf at next ⊢
  have hcode := vfy24_hasCode
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memcmp hmc _ (s.sp + 256#64) (s.sp + 56#64) node root
    (by rw [hnode]; decide) (by rw [hnode, hroot])
    F 0x233c40#64 target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hnode]) ?_)
  · try ac_rfl
  intro sf hpcf hrunf half hspf hcs hr
  wp_sym_steps 3
  have hs : sf.sp = s.sp := by rw [hspf]; simp [wp_norm]
  have hres : (if (BitVec.setWidth 32 (sf.readReg64 (Reg.gpr 0#5)) != 0#32) = true then 0#64 else 1#64) =
      (if node = root then 1#64 else 0#64) := by
    rw [BitVec.truncate_eq_setWidth] at hr
    by_cases hq : node = root
    · simp [hr.mpr hq, hq]
    · have : BitVec.setWidth 32 (sf.readReg64 (.gpr 0#5)) ≠ 0#32 := fun e => hq (hr.mp e)
      simp [this, hq]
  rw [hres]
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm] <;> try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm,hs]
  · simp [wp_norm]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) hcs).2.2

end Harness.Sha2.Vfy24
