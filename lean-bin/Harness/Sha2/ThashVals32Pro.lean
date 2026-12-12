import Harness.Sha2.ThashVals32Code
import Harness.Sha2.ThashVals32Base
import Harness.Perm
import Harness.Alloc.FinishGrowOk
import Harness.Keep
import Harness.Sha2.Sha256FromL1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.ThashVals32
open Harness.Sha2.Kg32 Harness.Adrs
arm64_proof_prelude

def savedRegs (s : State) (hole : BitVec 64) : SepProp :=
  (((s.sp - 2528#64) + 2464#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
       (((s.sp - 2528#64) + 2472#64) ↦₆₄ hole) ∗
       (((s.sp - 2528#64) + 2480#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
       (((s.sp - 2528#64) + 2488#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
       (((s.sp - 2528#64) + 2496#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
       (((s.sp - 2528#64) + 2504#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
       (((s.sp - 2528#64) + 2512#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
       (((s.sp - 2528#64) + 2520#64) ↦₆₄ s.readReg64 (.gpr 19#5))

theorem pro (hms : MemsetOk) (s : State)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227aa4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ (sf : State) (q : BitVec 64), sf.pc = 0x227ae0#64 → sf.status = .Running →
      sf.spAligned = true → sf.sp = s.sp - 2528#64 →
      sf.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 0#5) → sf.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 1#5) →
      sf.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 3#5) → sf.readReg64 (.gpr 22#5) = s.readReg64 (.gpr 2#5) →
      sf.readReg64 (.gpr 23#5) = sf.sp + 32#64 →
      KeepRegs [24#5, 25#5, 26#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf
        (memRegion (s.sp - 2528#64) 32 ∗ ((s.sp - 2528#64 + 54#64) ↦ₛ List.replicate 2282 0#8) ∗
         savedRegs s q ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 2528#64) 32 ∗ memRegion (s.sp - 2528#64 + 54#64) 2282 ∗
       memRegion ((s.sp - 2528#64) + 2464#64) 64 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp - 2528#64)) (N := 32) (n := 8) (k := 24) (b' := (s.sp - 2528#64) + 8#64) rfl rfl (by decide),
    memRegion_split' (b := (s.sp - 2528#64) + 8#64) (N := 24) (n := 8) (k := 16) (b' := (s.sp - 2528#64) + 16#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 2528#64) + 16#64) (N := 16) (n := 8) (k := 8) (b' := (s.sp - 2528#64) + 24#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 2528#64) + 2464#64) (N := 64) (n := 8) (k := 56) (b' := (s.sp - 2528#64) + 2472#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 2528#64) + 2472#64) (N := 56) (n := 8) (k := 48) (b' := (s.sp - 2528#64) + 2480#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 2528#64) + 2480#64) (N := 48) (n := 8) (k := 40) (b' := (s.sp - 2528#64) + 2488#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 2528#64) + 2488#64) (N := 40) (n := 8) (k := 32) (b' := (s.sp - 2528#64) + 2496#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 2528#64) + 2496#64) (N := 32) (n := 8) (k := 24) (b' := (s.sp - 2528#64) + 2504#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 2528#64) + 2504#64) (N := 24) (n := 8) (k := 16) (b' := (s.sp - 2528#64) + 2512#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 2528#64) + 2512#64) (N := 16) (n := 8) (k := 8) (b' := (s.sp - 2528#64) + 2520#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun t7 => ?_
  refine SepWP.exists_elim fun t6 => ?_
  refine SepWP.exists_elim fun t5 => ?_
  refine SepWP.exists_elim fun t4 => ?_
  refine SepWP.exists_elim fun t3 => ?_
  refine SepWP.exists_elim fun t2 => ?_
  refine SepWP.exists_elim fun t1 => ?_
  refine SepWP.exists_elim fun t0 => ?_
  refine SepWP.exists_elim fun y3 => ?_
  refine SepWP.exists_elim fun y2 => ?_
  refine SepWP.exists_elim fun y1 => ?_
  refine SepWP.exists_elim fun y0 => ?_
  have hcode := tv_hasCode
  wp_sym_steps 15
  wp_reframe [memRegion (s.sp - 2528#64 + 54#64) 2282]
  refine call_memset hms _ (s.sp - 2528#64 + 54#64) 0#8 2282 (by decide) _ 0x227ae0#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf pc run al sp hcs _
  obtain ⟨c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,fp,cv⟩ := hcs
  simp only [wp_norm] at sp c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 fp cv
  refine SepWP.weaken_pre ?_ (next sf t1 pc run al sp c19 c20 c21 c22
    (by rw [c23,sp]; bv_omega) ⟨?_,fp,cv⟩)
  · sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion (s.sp - 2528#64) 0#64)
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion ((s.sp - 2528#64) + 8#64) y1)
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion ((s.sp - 2528#64) + 16#64) y2)
    sep_frame_apply Harness.Alloc.entails_frame_left (pointsTo64_entails_memRegion ((s.sp - 2528#64) + 24#64) y3)
    rw [memRegion_split' (b := (s.sp - 2528#64)) (N := 32) (n := 8) (k := 24) (b' := (s.sp - 2528#64) + 8#64) rfl rfl (by decide),
      memRegion_split' (b := (s.sp - 2528#64) + 8#64) (N := 24) (n := 8) (k := 16) (b' := (s.sp - 2528#64) + 16#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
      memRegion_split' (b := (s.sp - 2528#64) + 16#64) (N := 16) (n := 8) (k := 8) (b' := (s.sp - 2528#64) + 24#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    unfold savedRegs
    exact Entails.of_eq (by frame_perm)
  · intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> assumption

end Harness.Sha2.ThashVals32
