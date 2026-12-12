import Harness.Sha2.Xmss32Code
import Harness.Sha2.Kg32Specs
import Harness.Sha2.Xmss16Frame
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xmss32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

def saved (s : State) : SepProp :=
  (((s.sp - 304#64) + 224#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
       (((s.sp - 304#64) + 232#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
       (((s.sp - 304#64) + 240#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
       (((s.sp - 304#64) + 248#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
       (((s.sp - 304#64) + 256#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
       (((s.sp - 304#64) + 264#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
       (((s.sp - 304#64) + 272#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
       (((s.sp - 304#64) + 280#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
       (((s.sp - 304#64) + 288#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
       (((s.sp - 304#64) + 296#64) ↦₆₄ s.readReg64 (.gpr 19#5))

theorem clearSaved (s : State) :
    saved s ⊢ memRegion ((s.sp - 304#64) + 224#64) 80 := by
  rw [saved,memRegion_split' (b := (s.sp - 304#64) + 224#64) (N := 80) (n := 8) (k := 72) (b' := (s.sp - 304#64) + 232#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 304#64) + 232#64) (N := 72) (n := 8) (k := 64) (b' := (s.sp - 304#64) + 240#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 304#64) + 240#64) (N := 64) (n := 8) (k := 56) (b' := (s.sp - 304#64) + 248#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 304#64) + 248#64) (N := 56) (n := 8) (k := 48) (b' := (s.sp - 304#64) + 256#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 304#64) + 256#64) (N := 48) (n := 8) (k := 40) (b' := (s.sp - 304#64) + 264#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 304#64) + 264#64) (N := 40) (n := 8) (k := 32) (b' := (s.sp - 304#64) + 272#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 304#64) + 272#64) (N := 32) (n := 8) (k := 24) (b' := (s.sp - 304#64) + 280#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 304#64) + 280#64) (N := 24) (n := 8) (k := 16) (b' := (s.sp - 304#64) + 288#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 304#64) + 288#64) (N := 16) (n := 8) (k := 8) (b' := (s.sp - 304#64) + 296#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  repeat' first | apply sepConj_mono | apply pointsTo64_entails_memRegion

theorem pro (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2270d0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State,
      t.pc = (if (s.readReg64 (.gpr 3#5)).truncate 32 = 0#32 then 0x227394#64 else 0x2270f0#64) →
      t.status = .Running → t.spAligned = true → t.sp = (s.sp - 304#64) →
      t.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 0#5) → KeepRegs [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t (saved s ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion ((s.sp - 304#64) + 224#64) 80 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp - 304#64) + 224#64) (N := 80) (n := 8) (k := 72) (b' := (s.sp - 304#64) + 232#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 304#64) + 232#64) (N := 72) (n := 8) (k := 64) (b' := (s.sp - 304#64) + 240#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 304#64) + 240#64) (N := 64) (n := 8) (k := 56) (b' := (s.sp - 304#64) + 248#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 304#64) + 248#64) (N := 56) (n := 8) (k := 48) (b' := (s.sp - 304#64) + 256#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 304#64) + 256#64) (N := 48) (n := 8) (k := 40) (b' := (s.sp - 304#64) + 264#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 304#64) + 264#64) (N := 40) (n := 8) (k := 32) (b' := (s.sp - 304#64) + 272#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 304#64) + 272#64) (N := 32) (n := 8) (k := 24) (b' := (s.sp - 304#64) + 280#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 304#64) + 280#64) (N := 24) (n := 8) (k := 16) (b' := (s.sp - 304#64) + 288#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 304#64) + 288#64) (N := 16) (n := 8) (k := 8) (b' := (s.sp - 304#64) + 296#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun w9 => ?_
  refine SepWP.exists_elim fun w8 => ?_
  refine SepWP.exists_elim fun w7 => ?_
  refine SepWP.exists_elim fun w6 => ?_
  refine SepWP.exists_elim fun w5 => ?_
  refine SepWP.exists_elim fun w4 => ?_
  refine SepWP.exists_elim fun w3 => ?_
  refine SepWP.exists_elim fun w2 => ?_
  refine SepWP.exists_elim fun w1 => ?_
  refine SepWP.exists_elim fun w0 => ?_
  have hcode := xmss_hasCode
  wp_sym_steps 8
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · unfold saved; frame_perm
  · simp only [wp_norm, Xmss16.cbz_cond]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
theorem epi (s0 s : State) (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2273b4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = s0.sp - 304#64) (hk : KeepRegs [27#5,28#5] s0 s)
    (next : ∀ sf : State, sf.pc = s0.readReg64 .lr → sf.status = .Running →
      sf.sp = s0.sp → CalleeSavedPreserved s0 sf → post sf (saved s0 ∗ F)) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) s (saved s0 ∗ F) post := by
  have hcode := xmss_hasCode
  rw [saved,← hsp]
  have finalsp : ∀ S : BitVec 64, S = s.sp + 304#64 → S = s0.sp := by intros; bv_omega
  clear hsp
  wp_sym_steps 7
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm,hrun]) ?_
  refine cast (congrArg (post _) ?_) (next _ ?_ ?_ ?_ ?_)
  · have eq := finalsp _ rfl
    rw [saved,← eq,BitVec.add_sub_cancel] <;> try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · apply finalsp; simp [wp_norm]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [wp_norm]
    all_goals first | exact hk.2.2 | exact hk.1 _ (by decide)


end Harness.Sha2.Xmss32
