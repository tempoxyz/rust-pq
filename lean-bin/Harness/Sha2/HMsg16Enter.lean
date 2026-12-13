import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

abbrev Park (s : State) : SepProp :=
  ((s.sp - 96#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
       ((s.sp - 88#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
       ((s.sp - 80#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗
       ((s.sp - 72#64) ↦₆₄ s.readReg64 (.gpr 27#5)) ∗
       ((s.sp - 64#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
       ((s.sp - 56#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
       ((s.sp - 48#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
       ((s.sp - 40#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
       ((s.sp - 32#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
       ((s.sp - 24#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
       ((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
       ((s.sp - 8#64) ↦₆₄ s.readReg64 (.gpr 19#5))

set_option maxHeartbeats 12000000 in
theorem enter (s : State) (vec pr ps pk pm : BitVec 64) (m len : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215d24#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = vec)
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 m)
    (x2 : s.readReg64 (.gpr 2#5) = pr)
    (x3 : s.readReg64 (.gpr 3#5) = ps)
    (x4 : s.readReg64 (.gpr 4#5) = pk)
    (x5 : s.readReg64 (.gpr 5#5) = pm)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 len)
    (next : ∀ t : State, t.pc = 0x21687c#64 → t.status = .Running → t.spAligned = true → t.sp = (s.sp - 560#64) →
      t.readReg64 .lr = 0x215d80#64 →
      t.readReg64 (.gpr 0#5) = ((s.sp - 560#64) + 88#64) →
      t.readReg64 (.gpr 1#5) = 0#64 →
      t.readReg64 (.gpr 2#5) = 16#64 →
      t.readReg64 (.gpr 3#5) = 1#64 →
      t.readReg64 (.gpr 4#5) = 1#64 →
      t.readReg64 (.gpr 28#5) = pr →
      t.readReg64 (.gpr 27#5) = ps →
      t.readReg64 (.gpr 25#5) = pk →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 23#5) = pm →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 19#5) = vec →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Park s ∗
       (((s.sp - 560#64) + 88#64) ↦₆₄ 0#64) ∗
       (((s.sp - 560#64) + 96#64) ↦₆₄ 1#64) ∗
       (((s.sp - 560#64) + 104#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 96#64) 8 ∗
       memRegion (s.sp - 88#64) 8 ∗
       memRegion (s.sp - 80#64) 8 ∗
       memRegion (s.sp - 72#64) 8 ∗
       memRegion (s.sp - 64#64) 8 ∗
       memRegion (s.sp - 56#64) 8 ∗
       memRegion (s.sp - 48#64) 8 ∗
       memRegion (s.sp - 40#64) 8 ∗
       memRegion (s.sp - 32#64) 8 ∗
       memRegion (s.sp - 24#64) 8 ∗
       memRegion (s.sp - 16#64) 8 ∗
       memRegion (s.sp - 8#64) 8 ∗
       memRegion ((s.sp - 96#64 - 464#64) + 88#64) 8 ∗
       memRegion ((s.sp - 96#64 - 464#64) + 96#64) 8 ∗
       memRegion ((s.sp - 96#64 - 464#64) + 104#64) 8 ∗ F) post := by
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z104 => ?_
  refine SepWP.exists_elim fun z96 => ?_
  refine SepWP.exists_elim fun z88 => ?_
  refine SepWP.exists_elim fun z552 => ?_
  refine SepWP.exists_elim fun z544 => ?_
  refine SepWP.exists_elim fun z536 => ?_
  refine SepWP.exists_elim fun z528 => ?_
  refine SepWP.exists_elim fun z520 => ?_
  refine SepWP.exists_elim fun z512 => ?_
  refine SepWP.exists_elim fun z504 => ?_
  refine SepWP.exists_elim fun z496 => ?_
  refine SepWP.exists_elim fun z488 => ?_
  refine SepWP.exists_elim fun z480 => ?_
  refine SepWP.exists_elim fun z472 => ?_
  refine SepWP.exists_elim fun z464 => ?_
  have hcode := hMsg16_hasCode
  wp_sym_steps 7
  wp_sym_steps 16
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Park,wp_norm, show s.sp - 96#64 - 464#64 = s.sp - 560#64 by bv_omega];try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ 560#64 hal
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
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 12000000 in
theorem choose (s : State) (len : Nat) (hl : len < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215dbc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len)
    (x24 : s.readReg64 (.gpr 24#5) = 16#64)
    (next : ∀ t : State, t.pc = (if len < 16 then 0x21627c#64 else 0x215dcc#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 24#5) = 32#64 →
      KeepRegsV [19#5, 20#5, 22#5, 23#5, 25#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 104#64) ↦₆₄ 32#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 104#64) ↦₆₄ 16#64) ∗ F) post := by
  have hcode := hMsg16_hasCode
  have le : (BitVec.ofNat 64 len).ule 15#64 = decide (len < 16) := by
    rw [show 15#64 = BitVec.ofNat 64 15 from rfl,
      ule_iff _ _ (by omega) (by decide)]
    simp only [Nat.lt_succ_iff]
  wp_sym_steps 4
  all_goals
    refine next _ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm]
    · simp [wp_norm,hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · refine ⟨fun r h => ?_,trivial,by simp [wp_norm]⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]

end Harness.Sha2.HMsg16
