import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch24Tick
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
import Harness.Sha2.SkBlocks24Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Sha2.SkBlocks24
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem setPad (s : State) (d : Info) (hms : MemsetOk) (a m j : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222814#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Target s d a m j)
    (next : ∀ t : State, t.pc = 0x22282c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Target t d a m j →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 46#64) ↦₈ 128#8) ∗
       (((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 47#64) ↦ₛ List.replicate 15 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 46#64) ↦₈ 0#8) ∗
       (((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 47#64) ↦ₛ List.replicate 15 0#8) ∗ F) post := by
  have hcode := fBatch24_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := r
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.weaken_pre (sepConj_mono_left
    (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 224#64 + BitVec.ofNat 64 (64*j) + 47#64))
      (by simp : (List.replicate 15 0#8).length = 15)))
    (call_memset hms _ (s.sp + 224#64 + BitVec.ofNat 64 (64*j) + 47#64) 0#8 15 (by decide)
    ((((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 46#64) ↦₈ 128#8) ∗ F) 0x22282c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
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
    (saveTarget _ t d a m j ?_ ts ct) ?_)
  · frame_perm
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · have cs := (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2
    simpa only [wp_norm] using cs

set_option maxHeartbeats 18000000 in
theorem padLane (s : State) (d : Info) (hms : MemsetOk) (a m j : Nat)
    (hm : m ≤ 128) (hj : j < m) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222814#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Target s d a m j)
    (next : ∀ t : State, t.pc = (if j+1 = m then 0x222868#64 else 0x222748#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d a m (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Stride s.sp m ∗
       ((s.sp + 8416#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ BitVec.ofNat 32 (a+j+0)) ∗
       ((s.sp + 8928#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ BitVec.ofNat 32 (a+j+1)) ∗
       (((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 46#64) ↦₈ 128#8) ∗
       (((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 47#64) ↦ₛ List.replicate 15 0#8) ∗
       (((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 62#64) ↦₈ 3#8) ∗
       (((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 63#64) ↦₈ 112#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Stride s.sp m ∗
       ((s.sp + 8416#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ 0#32) ∗
       ((s.sp + 8928#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ 0#32) ∗
       (((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 46#64) ↦₈ 0#8) ∗
       (((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 47#64) ↦ₛ List.replicate 15 0#8) ∗
       (((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 63#64) ↦₈ 0#8) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (setPad s d hms a m j
    (Stride s.sp m ∗
       ((s.sp + 8416#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ 0#32) ∗
       ((s.sp + 8928#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ 0#32) ∗
       (((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 63#64) ↦₈ 0#8) ∗ F) target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (store u d a m j hm hj lim
    ((((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 46#64) ↦₈ 128#8) ∗
       (((s.sp + 224#64 + BitVec.ofNat 64 (64*j)) + 47#64) ↦ₛ List.replicate 15 0#8) ∗ F) target post up ur ua ru ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu))
  rw [us];frame_perm

end Harness.Sha2.FBatch24
