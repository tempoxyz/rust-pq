import Slhdsa.Proofs.Keccak
import Spec.ShakeWords

/-! Little-endian word conversions shared by the scalar and batched SHAKE proofs. -/

open Aeneas Aeneas.Std Result
namespace slhdsa.Keccak

private theorem eight (b0 b1 b2 b3 b4 b5 b6 b7 : U8) :
    (core.num.U64.from_le_bytes (Array.make 8#usize [b0,b1,b2,b3,b4,b5,b6,b7])).bv =
      Spec.Keccak.laneBytes 0 [b0.bv,b1.bv,b2.bv,b3.bv,b4.bv,b5.bv,b6.bv,b7.bv] := by
  change (BitVec.fromLEBytes [b0.bv,b1.bv,b2.bv,b3.bv,b4.bv,b5.bv,b6.bv,b7.bv]).cast (by rfl) = _
  simp only [BitVec.fromLEBytes,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceMul,
    BitVec.cast_eq,Spec.Keccak.laneBytes]
  ext i hi
  interval_cases i <;> simp [BitVec.getElem_or,BitVec.getElem_shiftLeft,BitVec.getElem_setWidth,BitVec.getElem_xor]

theorem loaded (a : Array U8 8#usize) :
    (core.num.U64.from_le_bytes a).bv = Spec.Keccak.laneBytes 0 (bytes a.val) := by
  let xs := [a.val[0]!,a.val[1]!,a.val[2]!,a.val[3]!,a.val[4]!,a.val[5]!,a.val[6]!,a.val[7]!]
  have rebuild : a = Array.make 8#usize xs (by rfl) := by
    apply Aeneas.Std.Array.ext
    apply List.ext_getElem
    · simp [xs]
    · intro i hi _
      have lt : i < 8 := by simpa using hi
      interval_cases i <;> simp [xs,getElem!_pos]
  conv => lhs; rw [rebuild]
  rw [eight]
  congr 1
  exact congrArg (fun x : Array U8 8#usize => bytes x.val) rebuild.symm

theorem le_byte (w : U64) (b : Nat) (bound : b < 8) :
    (core.num.U64.to_le_bytes w).val[b]!.bv = (w.bv >>> (8*b)).truncate 8 := by
  have conv : (core.num.U64.to_le_bytes w).val = w.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    unfold core.num.U64.to_le_bytes
    rw [Array.from_val]
  rw [conv,getElem!_pos _ b (by simp [bound]),List.getElem_map]
  ext k hk
  have bit := BitVec.toLEBytes_getElem_testBit w.bv b k (by simp; omega) ⟨hk,by omega⟩
  simpa only [BitVec.getElem_eq_testBit_toNat,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    Nat.testBit_mod_two_pow,decide_true,BitVec.toNat_ofNat,Nat.testBit_shiftRight,hk,Bool.true_and] using bit

/-- Appending the eight bytes of one lane extends the FIPS 202 output by
exactly that lane, without another permutation. -/
theorem squeeze_lane (a : Array U64 25#usize) (i : Nat) (align : i % 8 = 0)
    (fit : i + 8 ≤ 136) :
    Spec.Keccak.squeeze (words a) 0 (i + 8) =
      Spec.Keccak.squeeze (words a) 0 i ++ bytes (core.num.U64.to_le_bytes a.val[i/8]!).val := by
  rw [Spec.Keccak.squeeze_short _ _ _ (by omega), Spec.Keccak.squeeze_short _ _ _ (by omega),
    List.range_add, List.map_append]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hl hr
    have lt : j < 8 := by simpa using hl
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add, bytes]
    rw [← getElem!_pos, le_byte _ j lt, Spec.Keccak.extractByte,
      show (i + j) / 8 = i / 8 by omega, show (i + j) % 8 = j by omega,
      words_at _ (by scalar_tac)]

end slhdsa.Keccak
