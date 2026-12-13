import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Duo
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk24Wide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.Forest Harness.Adrs Harness.Sha2.Kg24 Harness.Sha2.ThashVals16
arm64_proof_prelude

private theorem hi_guard (x : Nat) (h : x + 25 < 2^64) :
    ConditionHolds .LS (addsPState64 (BitVec.ofNat 64 x) 25#64) = true := by
  change (!ConditionHolds .HI _) = true
  rw [conditionHolds_hi_addsPState64]
  have no : (BitVec.ofNat 64 x + 25#64).ult (BitVec.ofNat 64 x) = false := by
    simp only [BitVec.ult,BitVec.toNat_add,BitVec.toNat_ofNat,decide_eq_false_iff_not]; omega
  rw [no,Bool.false_and];rfl

set_option maxHeartbeats 16000000 in
theorem lookup (s : State) (d : Args) (i j : Nat) (z : BitVec 64)
    (g : Good d 24) (hi : i < d.k) (hj : j < d.a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e350#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Rise s d i j)
    (next : ∀ t : State, t.pc = 0x21e384#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Access t i (d.sigp + BitVec.ofNat 64 (d.start 24 i + 24 + 24*j)) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 168#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       ((s.sp + 200#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 224#64) ↦₆₄ BitVec.ofNat 64 i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 168#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       ((s.sp + 200#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 224#64) ↦₆₄ z) ∗ F) post := by
  have hcode := fpk24_hasCode
  obtain ⟨x24, x22, x26, x7, x15, x5, x28⟩ := r
  have hl := g.sl
  have stop := g.range hi
  have hi0 : (d.start 24 i + 24 + 24*j) + 24 ≤ d.sig.length := by omega
  have ho : 24*(i*(d.a+1)+(j+1)) = (d.start 24 i + 24 + 24*j) := by
    rw [Args.start,Nat.mul_add,Nat.mul_add,Nat.mul_one];omega
  have he : BitVec.ofNat 64 (j+1) + BitVec.ofNat 64 i * BitVec.ofNat 64 (d.a+1) = BitVec.ofNat 64 ((i*(d.a+1)+(j+1))) := by
    rw [← BitVec.ofNat_mul,← BitVec.ofNat_add,Nat.add_comm]
  wp_sym_steps 3
  rw [he]
  wp_sym_steps 6
  have scale : (BitVec.ofNat 64 ((i*(d.a+1)+(j+1))) + BitVec.ofNat 64 ((i*(d.a+1)+(j+1))) <<< 1) <<< 3 = BitVec.ofNat 64 (d.start 24 i + 24 + 24*j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq];omega
  have ls := hi_guard (d.start 24 i + 24 + 24*j) (by omega)
  have safe : (BitVec.ofNat 64 d.sig.length).ult (BitVec.ofNat 64 (d.start 24 i + 24 + 24*j) + 24#64) = false := by
    simp only [BitVec.ult,BitVec.toNat_add,BitVec.toNat_ofNat,decide_eq_false_iff_not];omega
  simp only [scale,ls,ite_true,safe,Bool.false_eq_true,ite_false]
  wp_sym_steps 4
  refine C512.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> try assumption
  · simp [wp_norm]

end Harness.Sha2.Fpk24
