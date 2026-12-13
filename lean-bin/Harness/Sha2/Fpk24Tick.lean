import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Regs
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
theorem store (s : State) (d : Args) (i : Nat)
    (g : Good d 24) (hi : i < d.k)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e9f8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Target s d i)
    (next : ∀ t : State, t.pc = (if i+1 = d.k then 0x21ea38#64 else 0x21e900#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d (i+1) →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Stride s.sp d ∗
       ((s.sp + 2480#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (d.index i+0)) ∗
       ((s.sp + 2620#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (d.index i+1)) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 62#64) ↦₈ 3#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 63#64) ↦₈ 112#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Stride s.sp d ∗
       ((s.sp + 2480#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ 0#32) ∗
       ((s.sp + 2620#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ 0#32) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 63#64) ↦₈ 0#8) ∗ F) post := by
  have hcode := fpk24_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := r
  have hk := g.km
  have bx := g.index_bound hi
  have hi32 : i < 2^32 := by omega
  have st : BitVec.ofNat 64 (64*i) + 64#64 = BitVec.ofNat 64 (64*(i+1)) := by
    rw [show 64*(i+1) = 64*i + 64 by omega,BitVec.ofNat_add]
  have step : BitVec.ofNat 64 (d.start 24 i) + BitVec.ofNat 64 (24*(d.a+1)) = BitVec.ofNat 64 (d.start 24 (i+1)) := by
    rw [Args.start_inc,BitVec.ofNat_add]
  have z : BitVec.ofNat 64 (64*d.k) = BitVec.ofNat 64 (64*(i+1)) ↔ i+1=d.k := by
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat];omega
  have b : BitVec.setWidth 32 (BitVec.ofNat 64 (d.index i)) + 1#32 =
      BitVec.ofNat 32 (d.index i+1) := by
    rw [BitVec.ofNat_add,Shake.Fpk24.w32_of _ (by omega)]
  simp only [Stride] at next ⊢
  rw [← Shake.Fpk24.shl2 i (by omega)]
  wp_sym_steps 16
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,Shake.Fpk24.shl2 i (by omega),Nat.add_zero,Shake.Fpk16.tr64]
    try frame_perm
  · simp [wp_norm,z]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;>
      first | assumption | exact st | exact step | exact Shake.Fpk24.add1 i | rfl
  · simp [wp_norm]

end Harness.Sha2.Fpk24
