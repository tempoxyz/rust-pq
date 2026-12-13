import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Payload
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

set_option maxHeartbeats 22000000 in
theorem parts_of (a : List (BitVec 8)) (ha : a.length = 24) :
    ∃ p : Parts, p.bytes = a := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, rfl⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23, a = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] :=
    match a, ha with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23], _ => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, rfl⟩
  refine ⟨⟨(b1 ++ b0), (b9 ++ b8 ++ b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2), (b17 ++ b16 ++ b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10), (b23 ++ b22 ++ b21 ++ b20 ++ b19 ++ b18)⟩, ?_⟩
  simp only [Parts.bytes,List.cons.injEq,and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_slice

theorem visit_address (s : State) (i : Nat) :
    (s.sp + 2760#64) + BitVec.ofNat 64 i * 24#64 = (s.sp + 2760#64 + BitVec.ofNat 64 (24*i)) := by
  congr 1
  rw [BitVec.mul_comm,BitVec.ofNat_mul]

/-- The compiler uses OR, rather than ADD, to address byte 2. -/
theorem visit_aligned (s : State) (hal : s.spAligned = true) (i : Nat) :
    (s.sp + 2760#64 + BitVec.ofNat 64 (24*i)) ||| 2#64 = (s.sp + 2760#64 + BitVec.ofNat 64 (24*i)) + 2#64 := by
  have h : s.sp.toNat % 16 = 0 := by
    have eq : s.sp &&& 15#64 = 0#64 := eq_of_beq hal
    have hh := congrArg BitVec.toNat eq
    rw [BitVec.toNat_and, show (15#64).toNat = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at hh
    exact hh
  have e : (s.sp + 2760#64 + BitVec.ofNat 64 (24*i)) &&& 3#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,show (3#64).toNat = 2^2-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  symm
  apply BitVec.add_eq_or_of_and_eq_zero
  rw [show 2#64 = 3#64 &&& 2#64 from rfl,← BitVec.and_assoc,e]
  rfl

end Harness.Sha2.Fpk24
