import Harness.Sha2.ThashVals24Pro
import Harness.Sha2.ThashVals16OkL
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.ThashVals24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.C512
arm64_proof_prelude

def thashValsSpec :
    Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 64) × BitVec 32 × BitVec 64 ×
          BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8)) where
  pre := fun (out, seed, a, bp, st, layer, tree, typ, kp, w2, w3, bs) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = seed ∧
      s0.readReg64 (.gpr 2#5) = a ∧ s0.readReg64 (.gpr 3#5) = bp ∧
      st.length = 8 ∧ bs.length = 3264⌝ ∗
    memRegion out 24 ∗ (seed ↦ₛ enc64 st) ∗ Ad a layer tree typ kp w2 w3 ∗ (bp ↦ₛ bs) ∗
    (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ Tables ∗ ThashVals16.Tab2 ∗ stackFrameAt s0.sp 3888
  post := fun (out, seed, a, bp, st, layer, tree, typ, kp, w2, w3, bs) s0 _ =>
    (out ↦ₛ (SF.sha512From st 128 (valsMsg (adc layer tree typ kp w2 w3) bs)).take 24) ∗
    (seed ↦ₛ enc64 st) ∗ Ad a layer tree typ kp w2 w3 ∗ (bp ↦ₛ bs) ∗
    (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ Tables ∗ ThashVals16.Tab2 ∗ stackFrameAt s0.sp 3888

theorem frame (sp : BitVec 64) :
    stackFrameAt sp 3888 =
      stackFrameAt (sp - 2512#64) 1376 ∗
      memRegion (sp - 2512#64) 16 ∗
       memRegion ((sp - 2512#64) + 16#64) 2304 ∗
       memRegion ((sp - 2512#64) + 2320#64) 64 ∗
       memRegion ((sp - 2512#64) + 2384#64) 64 ∗
       memRegion ((sp - 2512#64) + 2448#64) 64 := by
  rw [show 3888 = 2512 + 1376 from rfl, stackFrameAt_split sp 2512 1376,
    stackFrameAt_eq_memRegion sp 2512 (by decide)]
  change memRegion (sp - 2512#64) 2512 ∗ _ = _
  rw [memRegion_split' (b := (sp - 2512#64)) (N := 2512) (n := 16) (k := 2496) (b' := (sp - 2512#64) + 16#64) rfl rfl (by decide),
    memRegion_split' (b := (sp - 2512#64) + 16#64) (N := 2496) (n := 2304) (k := 192) (b' := (sp - 2512#64) + 2320#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp - 2512#64) + 2320#64) (N := 192) (n := 64) (k := 128) (b' := (sp - 2512#64) + 2384#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp - 2512#64) + 2384#64) (N := 128) (n := 64) (k := 64) (b' := (sp - 2512#64) + 2448#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

theorem clearSaved (s : State) (q : BitVec 64) :
    savedRegs s q ⊢ memRegion ((s.sp - 2512#64) + 2448#64) 64 := by
  rw [savedRegs,memRegion_split' (b := (s.sp - 2512#64) + 2448#64) (N := 64) (n := 8) (k := 56) (b' := (s.sp - 2512#64) + 2456#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 2512#64) + 2456#64) (N := 56) (n := 8) (k := 48) (b' := (s.sp - 2512#64) + 2464#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 2512#64) + 2464#64) (N := 48) (n := 8) (k := 40) (b' := (s.sp - 2512#64) + 2472#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 2512#64) + 2472#64) (N := 40) (n := 8) (k := 32) (b' := (s.sp - 2512#64) + 2480#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 2512#64) + 2480#64) (N := 32) (n := 8) (k := 24) (b' := (s.sp - 2512#64) + 2488#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 2512#64) + 2488#64) (N := 24) (n := 8) (k := 16) (b' := (s.sp - 2512#64) + 2496#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp - 2512#64) + 2496#64) (N := 16) (n := 8) (k := 8) (b' := (s.sp - 2512#64) + 2504#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  repeat' first | apply sepConj_mono | apply pointsTo64_entails_memRegion

theorem epi (s0 s : State) (q : BitVec 64) (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220db4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = s0.sp - 2512#64) (hk : KeepRegs [24#5, 25#5, 26#5, 27#5, 28#5] s0 s)
    (next : ∀ sf : State, sf.pc = s0.readReg64 .lr → sf.status = .Running →
      sf.sp = s0.sp → CalleeSavedPreserved s0 sf → post sf (savedRegs s0 q ∗ F)) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) s (savedRegs s0 q ∗ F) post := by
  have hcode := tv_hasCode
  rw [savedRegs,← hsp]
  have finalsp : ∀ S : BitVec 64, S = s.sp + 2512#64 → S = s0.sp := by intros; bv_omega
  clear hsp
  wp_sym_steps 6
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm,hrun]) ?_
  refine cast (congrArg (post _) ?_) (next _ ?_ ?_ ?_ ?_)
  · have eq := finalsp _ rfl
    rw [savedRegs,← eq,BitVec.add_sub_cancel] <;> try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · apply finalsp; simp [wp_norm]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [wp_norm]
    all_goals first | exact hk.2.2 | exact hk.1 _ (by decide)

end Harness.Sha2.ThashVals24
