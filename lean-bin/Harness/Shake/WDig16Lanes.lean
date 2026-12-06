/-
Lane algebra for `wots_digits::<16>`'s checksum: `add v.4s` and `addv s, v.4s` on four 32-bit lanes.
-/
import Harness.Shake.WDig16Loop
open Arm64 ProofLib

namespace Harness.Shake.WDig16

set_option linter.unusedSimpArgs false

/-- Four 32-bit lanes, lane 0 lowest. -/
abbrev L4 (a b c d : BitVec 32) : BitVec 128 := (d ++ c) ++ (b ++ a)

theorem getLsbD_M (i : Nat) : (4294967295#128).getLsbD i = decide (i < 32) := by
  rw [show (4294967295#128) = BitVec.allOnes 128 >>> 96 from by decide]
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]; simp; omega

theorem lane0 (a b c d : BitVec 32) :
    (L4 a b c d >>> 0 &&& 4294967295#128) = BitVec.setWidth 128 a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, getLsbD_M, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_setWidth, Nat.zero_add]
  by_cases h : i < 32
  · simp [h, hi, show i < 64 by omega]
  · simp [h, BitVec.getLsbD_of_ge a i (by omega)]

theorem lane1 (a b c d : BitVec 32) :
    (L4 a b c d >>> 32 &&& 4294967295#128) = BitVec.setWidth 128 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, getLsbD_M, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h, hi, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega, show 32 + i - 32 = i by omega]
  · simp [h, BitVec.getLsbD_of_ge b i (by omega)]

theorem lane2 (a b c d : BitVec 32) :
    (L4 a b c d >>> 64 &&& 4294967295#128) = BitVec.setWidth 128 c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, getLsbD_M, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h, hi, show ¬ (64 + i < 64) by omega, show 64 + i - 64 = i by omega]
  · simp [h, BitVec.getLsbD_of_ge c i (by omega)]

theorem lane3 (a b c d : BitVec 32) :
    (L4 a b c d >>> 96 &&& 4294967295#128) = BitVec.setWidth 128 d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, getLsbD_M, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h, hi, show ¬ (96 + i < 64) by omega, show ¬ (96 + i - 64 < 32) by omega,
      show 96 + i - 64 - 32 = i by omega]
  · simp [h, BitVec.getLsbD_of_ge d i (by omega)]

theorem addlane (a e : BitVec 32) :
    (BitVec.setWidth 128 a + BitVec.setWidth 128 e &&& 4294967295#128) = BitVec.setWidth 128 (a + e) := by
  have ha := a.isLt; have he := e.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (4294967295#128).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
  omega

theorem join4 (p q r t : BitVec 32) :
    (0#128 ||| BitVec.setWidth 128 p <<< 0 ||| BitVec.setWidth 128 q <<< 32 |||
      BitVec.setWidth 128 r <<< 64 ||| BitVec.setWidth 128 t <<< 96) = L4 p q r t := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_zero]
  by_cases h1 : i < 32
  · simp [h1, hi, show i < 64 by omega, show i < 96 by omega, show ¬ (32 ≤ i) by omega,
      show ¬ (64 ≤ i) by omega, show ¬ (96 ≤ i) by omega]
  by_cases h2 : i < 64
  · simp [h1, h2, hi, show i < 96 by omega, show 32 ≤ i by omega, show ¬ (64 ≤ i) by omega,
      show ¬ (96 ≤ i) by omega, show i - 32 < 128 by omega, BitVec.getLsbD_of_ge p i (by omega)]
  by_cases h3 : i < 96
  · simp [h1, h2, h3, hi, show 32 ≤ i by omega, show 64 ≤ i by omega, show ¬ (96 ≤ i) by omega,
      show i - 32 < 128 by omega, show i - 64 < 128 by omega, show i - 64 < 32 by omega,
      BitVec.getLsbD_of_ge p i (by omega), BitVec.getLsbD_of_ge q (i - 32) (by omega)]
  · simp [h1, h2, h3, hi, show 32 ≤ i by omega, show 64 ≤ i by omega, show 96 ≤ i by omega,
      show i - 32 < 128 by omega, show i - 64 < 128 by omega, show i - 96 < 128 by omega,
      show ¬ (i - 64 < 32) by omega, show i - 64 - 32 = i - 96 by omega,
      BitVec.getLsbD_of_ge p i (by omega), BitVec.getLsbD_of_ge q (i - 32) (by omega),
      BitVec.getLsbD_of_ge r (i - 64) (by omega)]

/-- `add v.4s`, folded. -/
def add4 (x y : BitVec 128) : BitVec 128 := zipLanes 32 x y (fun a b => a + b) 4

theorem fold_add (x y : BitVec 128) :
    (0#128 ||| (((x >>> 0 &&& 4294967295#128) + (y >>> 0 &&& 4294967295#128) &&& 4294967295#128) <<< 0) ||| (((x >>> 32 &&& 4294967295#128) + (y >>> 32 &&& 4294967295#128) &&& 4294967295#128) <<< 32) ||| (((x >>> 64 &&& 4294967295#128) + (y >>> 64 &&& 4294967295#128) &&& 4294967295#128) <<< 64) ||| (((x >>> 96 &&& 4294967295#128) + (y >>> 96 &&& 4294967295#128) &&& 4294967295#128) <<< 96)) = add4 x y := rfl

theorem add4_L4 (a b c d e f g h : BitVec 32) :
    add4 (L4 a b c d) (L4 e f g h) = L4 (a + e) (b + f) (c + g) (d + h) := by
  rw [← fold_add, lane0, lane1, lane2, lane3, lane0, lane1, lane2, lane3, addlane, addlane, addlane,
    addlane, join4]

theorem addv_L4 (a b c d : BitVec 32) :
    BitVec.setWidth 32 ((Id.run ((forIn [:4] (0#128 : BitVec 128) (fun i __s =>
        (pure (ForInStep.yield (__s + (L4 a b c d >>> (i * 32) &&& 4294967295#128))) :
          Id (ForInStep (BitVec 128))))) >>= fun __s => pure __s)) &&& 4294967295#128) = a + b + c + d := by
  have h : (Id.run ((forIn [:4] (0#128 : BitVec 128) (fun i __s =>
        (pure (ForInStep.yield (__s + (L4 a b c d >>> (i * 32) &&& 4294967295#128))) :
          Id (ForInStep (BitVec 128))))) >>= fun __s => pure __s)) =
      0#128 + (L4 a b c d >>> 0 &&& 4294967295#128) + (L4 a b c d >>> 32 &&& 4294967295#128) +
        (L4 a b c d >>> 64 &&& 4294967295#128) + (L4 a b c d >>> 96 &&& 4294967295#128) := by
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  rw [h, lane0, lane1, lane2, lane3]
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (4294967295#128).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end Harness.Shake.WDig16
