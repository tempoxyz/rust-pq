import Harness.Sha2.PrfMsg32Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg32Fill
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

abbrev Saved (s : State) : SepProp :=
  ((s.sp - 64#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
       (((s.sp - 64#64) + 16#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
       (((s.sp - 64#64) + 24#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
       (((s.sp - 64#64) + 32#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
       (((s.sp - 64#64) + 40#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
       (((s.sp - 64#64) + 48#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
       (((s.sp - 64#64) + 56#64) ↦₆₄ s.readReg64 (.gpr 19#5))

set_option maxHeartbeats 18000000 in
theorem enter (s : State) (out pm : BitVec 64) (msg : List (BitVec 8))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223e64#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = out)
    (x1 : s.readReg64 (.gpr 1#5) = pm)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (next : ∀ t : State, t.pc = 0x21687c#64 → t.status = .Running → t.spAligned = true → t.sp = (s.sp - 736#64) →
      t.readReg64 .lr = 0x223ea8#64 →
      t.readReg64 (.gpr 0#5) = (t.sp + 72#64) →
      t.readReg64 (.gpr 1#5) = 0#64 →
      t.readReg64 (.gpr 2#5) = 32#64 →
      t.readReg64 (.gpr 3#5) = 1#64 →
      t.readReg64 (.gpr 4#5) = 1#64 →
      t.readReg64 (.gpr 22#5) = pm →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length →
      t.readReg64 (.gpr 19#5) = out →
      KeepRegsV [24#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (Saved s ∗
       (((s.sp - 736#64) + 72#64) ↦₆₄ 0#64) ∗
       (((s.sp - 736#64) + 80#64) ↦₆₄ 1#64) ∗
       (((s.sp - 736#64) + 88#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 64#64) 8 ∗
       memRegion ((s.sp - 64#64) + 16#64) 8 ∗
       memRegion ((s.sp - 64#64) + 24#64) 8 ∗
       memRegion ((s.sp - 64#64) + 32#64) 8 ∗
       memRegion ((s.sp - 64#64) + 40#64) 8 ∗
       memRegion ((s.sp - 64#64) + 48#64) 8 ∗
       memRegion ((s.sp - 64#64) + 56#64) 8 ∗
       memRegion ((s.sp - 64#64 - 672#64) + 72#64) 8 ∗
       memRegion ((s.sp - 64#64 - 672#64) + 80#64) 8 ∗
       memRegion ((s.sp - 64#64 - 672#64) + 88#64) 8 ∗ F) post := by
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z88 => ?_
  refine SepWP.exists_elim fun z80 => ?_
  refine SepWP.exists_elim fun z72 => ?_
  refine SepWP.exists_elim fun z728 => ?_
  refine SepWP.exists_elim fun z720 => ?_
  refine SepWP.exists_elim fun z712 => ?_
  refine SepWP.exists_elim fun z704 => ?_
  refine SepWP.exists_elim fun z696 => ?_
  refine SepWP.exists_elim fun z688 => ?_
  refine SepWP.exists_elim fun z672 => ?_
  have hcode := prfMsg32_hasCode
  wp_sym_steps 5
  wp_sym_steps 12
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Saved,wp_norm,show s.sp - 64#64 - 672#64 = s.sp - 736#64 by bv_omega];try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simp only [wp_norm]
    exact spAligned_sub _ 736#64 hal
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
  refine ⟨fun r h => ?_,trivial,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 10000000 in
theorem leave (s : State) (x29 x30 x23 x22 x21 x20 x19 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224168#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = x30 → t.status = .Running → t.sp = s.sp + 736#64 →
      (t.readReg64 (.gpr 29#5) = x29 ∧ t.readReg64 (.gpr 23#5) = x23 ∧ t.readReg64 (.gpr 22#5) = x22 ∧ t.readReg64 (.gpr 21#5) = x21 ∧ t.readReg64 (.gpr 20#5) = x20 ∧ t.readReg64 (.gpr 19#5) = x19) → KeepRegsV [24#5, 25#5, 26#5, 27#5, 28#5] s t →
      post t (((s.sp + 672#64) ↦₆₄ x29) ∗
       ((s.sp + 688#64) ↦₆₄ x30) ∗
       ((s.sp + 696#64) ↦₆₄ x23) ∗
       ((s.sp + 704#64) ↦₆₄ x22) ∗
       ((s.sp + 712#64) ↦₆₄ x21) ∗
       ((s.sp + 720#64) ↦₆₄ x20) ∗
       ((s.sp + 728#64) ↦₆₄ x19) ∗ F)) :
    SepWP Harness.Text.textProg x30 s (((s.sp + 672#64) ↦₆₄ x29) ∗
       ((s.sp + 688#64) ↦₆₄ x30) ∗
       ((s.sp + 696#64) ↦₆₄ x23) ∗
       ((s.sp + 704#64) ↦₆₄ x22) ∗
       ((s.sp + 712#64) ↦₆₄ x21) ∗
       ((s.sp + 720#64) ↦₆₄ x20) ∗
       ((s.sp + 728#64) ↦₆₄ x19) ∗ F) post := by
  have hcode := prfMsg32_hasCode
  wp_sym_steps 6
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm,hrun]) ?_
  refine cast (congrArg (post _) ?_) (next _ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · simp [wp_norm]
  · simp [wp_norm]
  refine ⟨fun r h => ?_,trivial,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]

end Harness.Sha2.PrfMsg32
