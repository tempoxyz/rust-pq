import Harness.Sha2.HMsg32Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

abbrev Park (s : State) : SepProp :=
  (((s.sp - 400#64) + 304#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
       (((s.sp - 400#64) + 312#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
       (((s.sp - 400#64) + 320#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗
       (((s.sp - 400#64) + 328#64) ↦₆₄ s.readReg64 (.gpr 27#5)) ∗
       (((s.sp - 400#64) + 336#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
       (((s.sp - 400#64) + 344#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
       (((s.sp - 400#64) + 352#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
       (((s.sp - 400#64) + 360#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
       (((s.sp - 400#64) + 368#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
       (((s.sp - 400#64) + 376#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
       (((s.sp - 400#64) + 384#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
       (((s.sp - 400#64) + 392#64) ↦₆₄ s.readReg64 (.gpr 19#5))

set_option maxHeartbeats 12000000 in
theorem enter (s : State) (vec pr ps pk pm : BitVec 64) (m len : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2241a0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = vec)
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 m)
    (x2 : s.readReg64 (.gpr 2#5) = pr)
    (x3 : s.readReg64 (.gpr 3#5) = ps)
    (x4 : s.readReg64 (.gpr 4#5) = pk)
    (x5 : s.readReg64 (.gpr 5#5) = pm)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 len)
    (next : ∀ t : State, t.pc = 0x21687c#64 → t.status = .Running → t.spAligned = true → t.sp = (s.sp - 400#64) →
      t.readReg64 .lr = 0x2241fc#64 →
      t.readReg64 (.gpr 0#5) = ((s.sp - 400#64) + 24#64) →
      t.readReg64 (.gpr 1#5) = 0#64 →
      t.readReg64 (.gpr 2#5) = 32#64 →
      t.readReg64 (.gpr 3#5) = 1#64 →
      t.readReg64 (.gpr 4#5) = 1#64 →
      t.readReg64 (.gpr 27#5) = pr →
      t.readReg64 (.gpr 26#5) = ps →
      t.readReg64 (.gpr 25#5) = pk →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 23#5) = pm →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 20#5) = vec →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Park s ∗
       (((s.sp - 400#64) + 24#64) ↦₆₄ 0#64) ∗
       (((s.sp - 400#64) + 32#64) ↦₆₄ 1#64) ∗
       (((s.sp - 400#64) + 40#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion ((s.sp - 400#64) + 304#64) 8 ∗
       memRegion ((s.sp - 400#64) + 312#64) 8 ∗
       memRegion ((s.sp - 400#64) + 320#64) 8 ∗
       memRegion ((s.sp - 400#64) + 328#64) 8 ∗
       memRegion ((s.sp - 400#64) + 336#64) 8 ∗
       memRegion ((s.sp - 400#64) + 344#64) 8 ∗
       memRegion ((s.sp - 400#64) + 352#64) 8 ∗
       memRegion ((s.sp - 400#64) + 360#64) 8 ∗
       memRegion ((s.sp - 400#64) + 368#64) 8 ∗
       memRegion ((s.sp - 400#64) + 376#64) 8 ∗
       memRegion ((s.sp - 400#64) + 384#64) 8 ∗
       memRegion ((s.sp - 400#64) + 392#64) 8 ∗
       memRegion ((s.sp - 400#64) + 24#64) 8 ∗
       memRegion ((s.sp - 400#64) + 32#64) 8 ∗
       memRegion ((s.sp - 400#64) + 40#64) 8 ∗ F) post := by
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z40 => ?_
  refine SepWP.exists_elim fun z32 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  refine SepWP.exists_elim fun z392 => ?_
  refine SepWP.exists_elim fun z384 => ?_
  refine SepWP.exists_elim fun z376 => ?_
  refine SepWP.exists_elim fun z368 => ?_
  refine SepWP.exists_elim fun z360 => ?_
  refine SepWP.exists_elim fun z352 => ?_
  refine SepWP.exists_elim fun z344 => ?_
  refine SepWP.exists_elim fun z336 => ?_
  refine SepWP.exists_elim fun z328 => ?_
  refine SepWP.exists_elim fun z320 => ?_
  refine SepWP.exists_elim fun z312 => ?_
  refine SepWP.exists_elim fun z304 => ?_
  have hcode := hMsg32_hasCode
  wp_sym_steps 23
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Park,wp_norm];try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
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
    (hpc : s.pc = 0x224238#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len)
    (x24 : s.readReg64 (.gpr 24#5) = 32#64)
    (next : ∀ t : State, t.pc = (if len < 32 then 0x224428#64 else 0x224248#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 24#5) = 64#64 →
      KeepRegsV [19#5, 20#5, 22#5, 23#5, 25#5, 26#5, 27#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 40#64) ↦₆₄ 64#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 40#64) ↦₆₄ 32#64) ∗ F) post := by
  have hcode := hMsg32_hasCode
  have le : (BitVec.ofNat 64 len).ule 31#64 = decide (len < 32) := by
    rw [show 31#64 = BitVec.ofNat 64 31 from rfl,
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

end Harness.Sha2.HMsg32
