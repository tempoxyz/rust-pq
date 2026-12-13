import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg16Fill
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

abbrev Saved (s : State) : SepProp :=
  ((s.sp - 96#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
       (((s.sp - 96#64) + 8#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
       (((s.sp - 96#64) + 16#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗
       (((s.sp - 96#64) + 24#64) ↦₆₄ s.readReg64 (.gpr 27#5)) ∗
       (((s.sp - 96#64) + 32#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
       (((s.sp - 96#64) + 40#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
       (((s.sp - 96#64) + 48#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
       (((s.sp - 96#64) + 56#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
       (((s.sp - 96#64) + 64#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
       (((s.sp - 96#64) + 72#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
       (((s.sp - 96#64) + 80#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
       (((s.sp - 96#64) + 88#64) ↦₆₄ s.readReg64 (.gpr 19#5))

set_option maxHeartbeats 18000000 in
theorem enter (s : State) (out pm : BitVec 64) (msg : List (BitVec 8))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215510#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = out)
    (x1 : s.readReg64 (.gpr 1#5) = pm)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (next : ∀ t : State, t.pc = 0x21687c#64 → t.status = .Running → t.spAligned = true → t.sp = (s.sp - 1040#64) →
      t.readReg64 .lr = 0x21555c#64 →
      t.readReg64 (.gpr 0#5) = (t.sp + 88#64) →
      t.readReg64 (.gpr 1#5) = 0#64 →
      t.readReg64 (.gpr 2#5) = 16#64 →
      t.readReg64 (.gpr 3#5) = 1#64 →
      t.readReg64 (.gpr 4#5) = 1#64 →
      t.readReg64 (.gpr 22#5) = pm →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 msg.length →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Saved s ∗
       (((s.sp - 1040#64) + 88#64) ↦₆₄ 0#64) ∗
       (((s.sp - 1040#64) + 96#64) ↦₆₄ 1#64) ∗
       (((s.sp - 1040#64) + 104#64) ↦₆₄ 0#64) ∗
       (((s.sp - 1040#64) + 56#64) ↦₆₄ out) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 96#64) 8 ∗
       memRegion ((s.sp - 96#64) + 8#64) 8 ∗
       memRegion ((s.sp - 96#64) + 16#64) 8 ∗
       memRegion ((s.sp - 96#64) + 24#64) 8 ∗
       memRegion ((s.sp - 96#64) + 32#64) 8 ∗
       memRegion ((s.sp - 96#64) + 40#64) 8 ∗
       memRegion ((s.sp - 96#64) + 48#64) 8 ∗
       memRegion ((s.sp - 96#64) + 56#64) 8 ∗
       memRegion ((s.sp - 96#64) + 64#64) 8 ∗
       memRegion ((s.sp - 96#64) + 72#64) 8 ∗
       memRegion ((s.sp - 96#64) + 80#64) 8 ∗
       memRegion ((s.sp - 96#64) + 88#64) 8 ∗
       memRegion ((s.sp - 96#64 - 944#64) + 88#64) 8 ∗
       memRegion ((s.sp - 96#64 - 944#64) + 96#64) 8 ∗
       memRegion ((s.sp - 96#64 - 944#64) + 104#64) 8 ∗
       memRegion ((s.sp - 96#64 - 944#64) + 56#64) 8 ∗ F) post := by
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z56 => ?_
  refine SepWP.exists_elim fun z104 => ?_
  refine SepWP.exists_elim fun z96 => ?_
  refine SepWP.exists_elim fun z88 => ?_
  refine SepWP.exists_elim fun z1032 => ?_
  refine SepWP.exists_elim fun z1024 => ?_
  refine SepWP.exists_elim fun z1016 => ?_
  refine SepWP.exists_elim fun z1008 => ?_
  refine SepWP.exists_elim fun z1000 => ?_
  refine SepWP.exists_elim fun z992 => ?_
  refine SepWP.exists_elim fun z984 => ?_
  refine SepWP.exists_elim fun z976 => ?_
  refine SepWP.exists_elim fun z968 => ?_
  refine SepWP.exists_elim fun z960 => ?_
  refine SepWP.exists_elim fun z952 => ?_
  refine SepWP.exists_elim fun z944 => ?_
  have hcode := prfMsg16_hasCode
  wp_sym_steps 7
  wp_sym_steps 12
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Saved,wp_norm,show s.sp - 96#64 - 944#64 = s.sp - 1040#64 by bv_omega];try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simp only [wp_norm]
    exact spAligned_sub _ 1040#64 hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 10000000 in
theorem leave (s : State) (x29 x30 x28 x27 x26 x25 x24 x23 x22 x21 x20 x19 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215ce4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = x30 → t.status = .Running → t.sp = s.sp + 1040#64 →
      (t.readReg64 (.gpr 29#5) = x29 ∧ t.readReg64 (.gpr 28#5) = x28 ∧ t.readReg64 (.gpr 27#5) = x27 ∧ t.readReg64 (.gpr 26#5) = x26 ∧ t.readReg64 (.gpr 25#5) = x25 ∧ t.readReg64 (.gpr 24#5) = x24 ∧ t.readReg64 (.gpr 23#5) = x23 ∧ t.readReg64 (.gpr 22#5) = x22 ∧ t.readReg64 (.gpr 21#5) = x21 ∧ t.readReg64 (.gpr 20#5) = x20 ∧ t.readReg64 (.gpr 19#5) = x19) → calleeSavedVRegs t = calleeSavedVRegs s →
      post t (((s.sp + 944#64) ↦₆₄ x29) ∗
       ((s.sp + 952#64) ↦₆₄ x30) ∗
       ((s.sp + 960#64) ↦₆₄ x28) ∗
       ((s.sp + 968#64) ↦₆₄ x27) ∗
       ((s.sp + 976#64) ↦₆₄ x26) ∗
       ((s.sp + 984#64) ↦₆₄ x25) ∗
       ((s.sp + 992#64) ↦₆₄ x24) ∗
       ((s.sp + 1000#64) ↦₆₄ x23) ∗
       ((s.sp + 1008#64) ↦₆₄ x22) ∗
       ((s.sp + 1016#64) ↦₆₄ x21) ∗
       ((s.sp + 1024#64) ↦₆₄ x20) ∗
       ((s.sp + 1032#64) ↦₆₄ x19) ∗ F)) :
    SepWP Harness.Text.textProg x30 s (((s.sp + 944#64) ↦₆₄ x29) ∗
       ((s.sp + 952#64) ↦₆₄ x30) ∗
       ((s.sp + 960#64) ↦₆₄ x28) ∗
       ((s.sp + 968#64) ↦₆₄ x27) ∗
       ((s.sp + 976#64) ↦₆₄ x26) ∗
       ((s.sp + 984#64) ↦₆₄ x25) ∗
       ((s.sp + 992#64) ↦₆₄ x24) ∗
       ((s.sp + 1000#64) ↦₆₄ x23) ∗
       ((s.sp + 1008#64) ↦₆₄ x22) ∗
       ((s.sp + 1016#64) ↦₆₄ x21) ∗
       ((s.sp + 1024#64) ↦₆₄ x20) ∗
       ((s.sp + 1032#64) ↦₆₄ x19) ∗ F) post := by
  have hcode := prfMsg16_hasCode
  wp_sym_steps 8
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm,hrun]) ?_
  refine cast (congrArg (post _) ?_) (next _ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

end Harness.Sha2.PrfMsg16
