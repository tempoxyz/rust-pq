import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Duo
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk32Wide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.Forest Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

private theorem bound (x : BitVec 64) :
    31#64 ||| (x &&& 576460752303423487#64) <<< 5 = x <<< 5 + 31#64 := by
  have h : (x <<< 5) &&& 31#64 = 0#64 := by bv_slice
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h]
  bv_slice

set_option maxHeartbeats 16000000 in
theorem lookup (s : State) (d : Args) (i j : Nat) (z : BitVec 64)
    (g : Good d 32) (hi : i < d.k) (hj : j < d.a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22510c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Rise s d i j)
    (next : ∀ t : State, t.pc = 0x225138#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Access t i (d.sigp + BitVec.ofNat 64 (d.start 32 i + 32 + 32*j)) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 232#64) ↦₆₄ z) ∗ F) post := by
  have hcode := fpk32_hasCode
  obtain ⟨x20, x22, x26, x19, x15, x6, x28⟩ := r
  have hl := g.sl
  have stop := g.range hi
  have hi0 : (d.start 32 i + 32 + 32*j) + 32 ≤ d.sig.length := by omega
  have ho : 32*(i*(d.a+1)+(j+1)) = (d.start 32 i + 32 + 32*j) := by
    rw [Args.start,Nat.mul_add,Nat.mul_add,Nat.mul_one];omega
  have he : BitVec.ofNat 64 (j+1) + BitVec.ofNat 64 i * BitVec.ofNat 64 (d.a+1) = BitVec.ofNat 64 ((i*(d.a+1)+(j+1))) := by
    rw [← BitVec.ofNat_mul,← BitVec.ofNat_add,Nat.add_comm]
  wp_sym_steps 4
  rw [he]
  wp_sym_steps 3
  have scale : BitVec.ofNat 64 ((i*(d.a+1)+(j+1))) <<< 5 = BitVec.ofNat 64 (d.start 32 i + 32 + 32*j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq];omega
  have safe : (BitVec.ofNat 64 d.sig.length).ule (BitVec.ofNat 64 (d.start 32 i + 32 + 32*j) + 31#64) = false := by
    simp only [BitVec.ule,BitVec.toNat_add,BitVec.toNat_ofNat,decide_eq_false_iff_not];omega
  simp only [bound,scale,safe,Bool.false_eq_true,ite_false]
  wp_sym_steps 4
  refine C512.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm,scale] <;> try assumption
  · simp [wp_norm]

end Harness.Sha2.Fpk32
