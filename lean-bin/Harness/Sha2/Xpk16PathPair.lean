import Harness.Sha2.Xpk16Code
import Harness.Sha2.Xpk16Math
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk16Path
import Harness.Sha2.Xpk16PathHead
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

theorem select_order (s : State) (seed tree q : BitVec 64) (j ti r extra : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = (if ti % 2 = 1 then 0x218f88#64 else 0x219074#64)) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 4496#64)) (x2 : s.readReg64 (.gpr 2#5) = (s.sp + 208#64))
    (reg : Paired s seed tree q j ti r extra)
    (next : ∀ t : State, t.pc = 0x219664#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x218f98#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 4496#64) →
      t.readReg64 (.gpr 1#5) = seed →
      t.readReg64 (.gpr 2#5) = (s.sp + 208#64) →
      t.readReg64 (.gpr 3#5) = (if ti % 2 = 1 then q else (s.sp + 168#64)) →
      t.readReg64 (.gpr 4#5) = (if ti % 2 = 1 then (s.sp + 168#64) else q) →
      Paired t seed tree q j ti r extra →
      SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := xpk16_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := reg
  by_cases h : ti % 2 = 1
  · simp only [h,ite_true] at hpc next
    wp_sym_steps 4
    refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try (simp [wp_norm,hrun] <;> assumption)
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> assumption
  · simp only [h,ite_false] at hpc next
    wp_sym_steps 5
    refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try (simp [wp_norm,hrun] <;> assumption)
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> assumption

theorem hash_pair (hms : MemsetOk) (s : State) (seed tree q : BitVec 64) (j ti r extra : Nat) (layer : BitVec 32)
    (pk leaf auth : List (BitVec 8)) (hl : leaf.length = 16) (ha : auth.length = 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = (if ti % 2 = 1 then 0x218f88#64 else 0x219074#64)) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 4496#64)) (x2 : s.readReg64 (.gpr 2#5) = (s.sp + 208#64))
    (reg : Paired s seed tree q j ti r extra)
    (next : ∀ t : State, t.pc = 0x218f98#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Paired t seed tree q j ti r extra →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4496#64) ↦ₛ up pk layer tree 2#32 0#32 j ti leaf auth) ∗
       Ad (s.sp + 208#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (ti/2)) ∗
       ((s.sp + 168#64) ↦ₛ leaf) ∗
       (q ↦ₛ auth) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       PairLen ∗
       stackFrameAt s.sp 416 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 4496#64) 16 ∗
       Ad (s.sp + 208#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (ti/2)) ∗
       ((s.sp + 168#64) ↦ₛ leaf) ∗
       (q ↦ₛ auth) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       PairLen ∗
       stackFrameAt s.sp 416 ∗ F) post := by
  refine select_order s seed tree q j ti r extra _ target post hpc hrun hal x0 x2 reg ?_
  intro t tp tr ta ts tv tl t0 t1 t2 t3 t4 rt
  refine Harness.Sha2.Sched.pre_eq ?_ (Xmss16.call_pair (ThashPair16.thash_pair_ok hms) t
    (s.sp + 4496#64) seed (s.sp + 208#64) (if ti % 2 = 1 then q else (s.sp + 168#64)) (if ti % 2 = 1 then (s.sp + 168#64) else q)
    (seedSt pk) layer tree 2#32 0#32 (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (ti/2))
    (if ti % 2 = 1 then auth else leaf) (if ti % 2 = 1 then leaf else auth) (seedSt_length pk) (by split <;> assumption) (by split <;> assumption)
    F 0x218f98#64 target post tp tr ta tl t0 t1 t2 t3 t4 ?_)
  · rw [ts]
    by_cases h : ti % 2 = 1 <;> simp only [h,ite_true,ite_false] <;> frame_perm
  intro u upc ur ua us cs
  have ru := Paired.after_call rt cs us
  have uv := (KeepRegsV.of_calleeSaved (rs := []) (by simp) cs).2.2
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next u upc ur ua us (uv.trans tv) ru)
  by_cases h : ti % 2 = 1 <;> simp only [up,h,ite_true,ite_false] <;> frame_perm

end Harness.Sha2.Xpk16
