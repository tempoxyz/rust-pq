import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Tick
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
import Harness.Sha2.SkBlocks24Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.ThashVals16 Harness.Sha2.SkBlocks24
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem setPad (s : State) (d : Args) (hms : MemsetOk) (i : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e9e0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Target s d i)
    (next : ∀ t : State, t.pc = 0x21e9f8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Target t d i →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 46#64) ↦₈ 128#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 47#64) ↦ₛ List.replicate 15 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 46#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 47#64) ↦ₛ List.replicate 15 0#8) ∗ F) post := by
  have hcode := fpk24_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := r
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.weaken_pre (sepConj_mono_left
    (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 240#64 + BitVec.ofNat 64 (64*i) + 47#64))
      (by simp : (List.replicate 15 0#8).length = 15)))
    (call_memset hms _ (s.sp + 240#64 + BitVec.ofNat 64 (64*i) + 47#64) 0#8 15 (by decide)
    ((((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 46#64) ↦₈ 128#8) ∗ F) 0x21e9f8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by simpa only [wp_norm] using ts)
    (saveTarget _ t d i ?_ ts ct) ?_)
  · frame_perm
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · have cs := (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2
    simpa only [wp_norm] using cs

set_option maxHeartbeats 16000000 in
theorem padLane (s : State) (d : Args) (hms : MemsetOk) (i : Nat)
    (g : Good d 24) (hi : i < d.k)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e9e0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Target s d i)
    (next : ∀ t : State, t.pc = (if i+1 = d.k then 0x21ea38#64 else 0x21e900#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d (i+1) →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Stride s.sp d ∗
       ((s.sp + 2480#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (d.index i+0)) ∗
       ((s.sp + 2620#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (d.index i+1)) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 46#64) ↦₈ 128#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 47#64) ↦ₛ List.replicate 15 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 62#64) ↦₈ 3#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 63#64) ↦₈ 112#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Stride s.sp d ∗
       ((s.sp + 2480#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ 0#32) ∗
       ((s.sp + 2620#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ 0#32) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 46#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 47#64) ↦ₛ List.replicate 15 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 63#64) ↦₈ 0#8) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (setPad s d hms i
    (Stride s.sp d ∗
       ((s.sp + 2480#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ 0#32) ∗
       ((s.sp + 2620#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ 0#32) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 63#64) ↦₈ 0#8) ∗
       F) target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (store u d i g hi ((((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 46#64) ↦₈ 128#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 47#64) ↦ₛ List.replicate 15 0#8) ∗
       F)
    target post up ur ua ru ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu))
  rw [us];frame_perm

end Harness.Sha2.Fpk24
