import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32Regs
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
import Harness.Sha2.SkBlocks32Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Sha2.SkBlocks32
arm64_proof_prelude

theorem seven (p : BitVec 64) :
    ((p + 55#64) ↦ₛ List.replicate 7 0#8) =
      (((p + 55#64) ↦₈ 0#8) ∗
       ((p + 56#64) ↦₈ 0#8) ∗
       ((p + 57#64) ↦₈ 0#8) ∗
       ((p + 58#64) ↦₈ 0#8) ∗
       ((p + 59#64) ↦₈ 0#8) ∗
       ((p + 60#64) ↦₈ 0#8) ∗
       ((p + 61#64) ↦₈ 0#8)) := by
  rw [show List.replicate 7 0#8 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] from rfl]
  simp only [pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.add_assoc,BitVec.reduceAdd]

set_option maxHeartbeats 18000000 in
theorem store (s : State) (d : Info) (a m j : Nat)
    (hm : m ≤ 128) (hj : j < m) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228e84#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Target s d a m j)
    (next : ∀ t : State, t.pc = (if j+1 = m then 0x228ee4#64 else 0x228db8#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d a m (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Stride s.sp m ∗
       ((s.sp + 8448#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ BitVec.ofNat 32 (a+j+0)) ∗
       ((s.sp + 8960#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ BitVec.ofNat 32 (a+j+1)) ∗
       (((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + 54#64) ↦₈ 128#8) ∗
       (((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + 55#64) ↦ₛ List.replicate 7 0#8) ∗
       (((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + 62#64) ↦₈ 3#8) ∗
       (((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + 63#64) ↦₈ 176#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Stride s.sp m ∗
       ((s.sp + 8448#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ 0#32) ∗
       ((s.sp + 8960#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ 0#32) ∗
       (((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + 54#64) ↦₈ 0#8) ∗
       (((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + 55#64) ↦ₛ List.replicate 7 0#8) ∗
       (((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 256#64 + BitVec.ofNat 64 (64*j)) + 63#64) ↦₈ 0#8) ∗ F) post := by
  have hcode := fBatch32_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := r
  have st : BitVec.ofNat 64 (64*j) + 64#64 = BitVec.ofNat 64 (64*(j+1)) := by
    rw [show 64*(j+1) = 64*j + 64 by omega,BitVec.ofNat_add]
  have z : BitVec.ofNat 64 m = BitVec.ofNat 64 (j+1) ↔ j+1=m := by
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat];omega
  have inc : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j+1) := Shake.Fpk24.add1 j
  have hi : a+j < 2^32 := by omega
  simp only [Stride,seven] at next ⊢
  rw [← Shake.Fpk24.shl2 j (by omega)]
  wp_sym_steps 24
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,Shake.Fpk24.shl2 j (by omega),Nat.add_zero,Shake.Fpk16.tr64,
      Shake.Fpk24.w32_of a (by omega),Shake.Fpk24.w32_of j (by omega), ← BitVec.ofNat_add]
    try frame_perm
  · simp [wp_norm,z]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;>
      first | assumption | exact st | exact inc | rfl
  · simp [wp_norm]

end Harness.Sha2.FBatch32
