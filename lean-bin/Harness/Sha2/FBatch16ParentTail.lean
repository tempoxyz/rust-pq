import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16ParentRegs
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
import Harness.Sha2.Chain16Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

namespace Reduce

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
theorem writeTail (s : State) (a m j : Nat) (prev last : BitVec 32) (hj : j < m) (hm : m ≤ 64) (lim : a+m < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bc68#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Place s a m j)
    (next : ∀ t : State, t.pc = (if j+1 = m then 0x21bcb8#64 else 0x21bb8c#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Inner t a m (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 8432#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ BitVec.ofNat 32 (a+j+0)) ∗
       ((s.sp + 8944#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ BitVec.ofNat 32 (a+j+1)) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 54#64) ↦₈ 128#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 55#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 56#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 57#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 58#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 59#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 60#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 61#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 62#64) ↦₈ 3#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 63#64) ↦₈ 176#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 8432#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ prev) ∗
       ((s.sp + 8944#64 + BitVec.ofNat 64 (4*j)) ↦₃₂ last) ∗
       memRegion ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 54#64) 10 ∗ F) post := by
  have hcode := fBatch16_hasCode
  rw [memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 54#64)) (N := 10) (n := 1) (k := 9)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 55#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 55#64)) (N := 9) (n := 1) (k := 8)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 56#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 56#64)) (N := 8) (n := 1) (k := 7)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 57#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 57#64)) (N := 7) (n := 1) (k := 6)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 58#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 58#64)) (N := 6) (n := 1) (k := 5)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 59#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 59#64)) (N := 5) (n := 1) (k := 4)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 60#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 60#64)) (N := 4) (n := 1) (k := 3)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 61#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 61#64)) (N := 3) (n := 1) (k := 2)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 62#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide),
    memRegion_split' (b := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 62#64)) (N := 2) (n := 1) (k := 1)
      (b' := ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 63#64)) rfl (by rw [BitVec.add_assoc (s.sp + 240#64 + BitVec.ofNat 64 (64*j))]; rfl) (by decide)]
  simp only [memRegion_one,sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z63 => ?_
  refine SepWP.exists_elim fun z62 => ?_
  refine SepWP.exists_elim fun z61 => ?_
  refine SepWP.exists_elim fun z60 => ?_
  refine SepWP.exists_elim fun z59 => ?_
  refine SepWP.exists_elim fun z58 => ?_
  refine SepWP.exists_elim fun z57 => ?_
  refine SepWP.exists_elim fun z56 => ?_
  refine SepWP.exists_elim fun z55 => ?_
  refine SepWP.exists_elim fun z54 => ?_
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := r
  have st : BitVec.ofNat 64 (64*j) + 64#64 = BitVec.ofNat 64 (64*(j+1)) := by rw [Nat.mul_succ,BitVec.ofNat_add]
  have ctr : BitVec.ofNat 64 (4*j) + 4#64 = BitVec.ofNat 64 (4*(j+1)) := by rw [Nat.mul_succ,BitVec.ofNat_add]
  have va : (s.sp + BitVec.ofNat 64 (9456+32*j+16)) + 32#64 = (s.sp + BitVec.ofNat 64 (9456+32*(j+1)+16)) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add];congr 2 <;> omega
  have word := Shake.Fpk24.w32_of (a+j) (by omega)
  have inc : BitVec.setWidth 64 (BitVec.ofNat 32 (a+j) + 1#32) =
      BitVec.ofNat 64 (a+(j+1)) := by
    rw [Chain16.ofNat_succ32, Shake.Fpk24.w64_of32 _ (by omega),Nat.add_assoc]
  have z : BitVec.ofNat 64 (64*m) = BitVec.ofNat 64 (64*(j+1)) ↔ j+1=m := by
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat];omega
  wp_sym_steps 20
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,Nat.add_zero,
      Shake.Fpk24.w32_of (a+(j+1)) (by omega),Nat.add_assoc]
    try frame_perm
  · simp [wp_norm,z]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;>
      first | assumption | exact ctr | exact st | exact va | exact inc | rfl
  · simp [wp_norm]

end Reduce

end Harness.Sha2.FBatch16
