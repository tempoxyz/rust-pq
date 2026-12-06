/-
Glue for `wots_digits::<16>`: the frame's pieces, the digit buffer as 32 cells, the checksum
registers as numbers, and the arena pieces the two tails leave, merged.
-/
import Harness.Shake.WDig16Tail
import Harness.Shake.WDig16Spec
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Fpk16

namespace Harness.Shake.WDig16

arm64_proof_prelude

/-- The 240-byte frame: the checksum scratch, then 14 words. -/
theorem frame240 (p : BitVec 64) : memRegion p 240 =
    (memRegion p 128 ∗
      memRegion (p + 128#64) 8 ∗
      memRegion (p + 136#64) 8 ∗
      memRegion (p + 144#64) 8 ∗
      memRegion (p + 152#64) 8 ∗
      memRegion (p + 160#64) 8 ∗
      memRegion (p + 168#64) 8 ∗
      memRegion (p + 176#64) 8 ∗
      memRegion (p + 184#64) 8 ∗
      memRegion (p + 192#64) 8 ∗
      memRegion (p + 200#64) 8 ∗
      memRegion (p + 208#64) 8 ∗
      memRegion (p + 216#64) 8 ∗
      memRegion (p + 224#64) 8 ∗
      memRegion (p + 232#64) 8) := by
  rw [memRegion_split (p) 128 112 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 128#64) 8 104 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 136#64) 8 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 144#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 152#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 160#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 168#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 176#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 184#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 192#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 200#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 208#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 216#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 224#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- The checksum scratch as 16 words. -/
theorem region128 (p : BitVec 64) : memRegion p 128 =
    (memRegion p 8 ∗
      memRegion (p + 8#64) 8 ∗
      memRegion (p + 16#64) 8 ∗
      memRegion (p + 24#64) 8 ∗
      memRegion (p + 32#64) 8 ∗
      memRegion (p + 40#64) 8 ∗
      memRegion (p + 48#64) 8 ∗
      memRegion (p + 56#64) 8 ∗
      memRegion (p + 64#64) 8 ∗
      memRegion (p + 72#64) 8 ∗
      memRegion (p + 80#64) 8 ∗
      memRegion (p + 88#64) 8 ∗
      memRegion (p + 96#64) 8 ∗
      memRegion (p + 104#64) 8 ∗
      memRegion (p + 112#64) 8 ∗
      memRegion (p + 120#64) 8) := by
  rw [memRegion_split (p) 8 120 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 8#64) 8 112 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 16#64) 8 104 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 24#64) 8 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 32#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 40#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 48#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 56#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 64#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 72#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 80#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 88#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 96#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 104#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 112#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem enc_cons (p : BitVec 64) (d : Nat) (ds : List Nat) :
    (p ↦ₛ enc (d :: ds)) = (p ↦₃₂ BitVec.ofNat 32 d) ∗ ((p + 4#64) ↦ₛ enc ds) := by
  simp only [enc, List.flatMap_cons]
  rw [pointsToBytes_append, unpack32_length, ← pointsTo32_eq_pointsToBytes]

/-- 32 digits as the cells `block` reads. -/
theorem enc32 (p : BitVec 64) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 : Nat) :
    (p ↦ₛ enc [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31]) = Digs p (BitVec.ofNat 32 d0) (BitVec.ofNat 32 d1) (BitVec.ofNat 32 d2) (BitVec.ofNat 32 d3) (BitVec.ofNat 32 d4) (BitVec.ofNat 32 d5) (BitVec.ofNat 32 d6) (BitVec.ofNat 32 d7) (BitVec.ofNat 32 d8) (BitVec.ofNat 32 d9) (BitVec.ofNat 32 d10) (BitVec.ofNat 32 d11) (BitVec.ofNat 32 d12) (BitVec.ofNat 32 d13) (BitVec.ofNat 32 d14) (BitVec.ofNat 32 d15) (BitVec.ofNat 32 d16) (BitVec.ofNat 32 d17) (BitVec.ofNat 32 d18) (BitVec.ofNat 32 d19) (BitVec.ofNat 32 d20) (BitVec.ofNat 32 d21) (BitVec.ofNat 32 d22) (BitVec.ofNat 32 d23) (BitVec.ofNat 32 d24) (BitVec.ofNat 32 d25) (BitVec.ofNat 32 d26) (BitVec.ofNat 32 d27) (BitVec.ofNat 32 d28) (BitVec.ofNat 32 d29) (BitVec.ofNat 32 d30) (BitVec.ofNat 32 d31) := by
  simp only [enc_cons, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [enc, List.flatMap_nil, pointsToBytes_nil, sepConj_emp]

theorem sum32 (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 : Nat) :
    BitVec.ofNat 32 d0 + BitVec.ofNat 32 d1 + BitVec.ofNat 32 d2 + BitVec.ofNat 32 d3 + BitVec.ofNat 32 d4 + BitVec.ofNat 32 d5 + BitVec.ofNat 32 d6 + BitVec.ofNat 32 d7 + BitVec.ofNat 32 d8 + BitVec.ofNat 32 d9 + BitVec.ofNat 32 d10 + BitVec.ofNat 32 d11 + BitVec.ofNat 32 d12 + BitVec.ofNat 32 d13 + BitVec.ofNat 32 d14 + BitVec.ofNat 32 d15 + BitVec.ofNat 32 d16 + BitVec.ofNat 32 d17 + BitVec.ofNat 32 d18 + BitVec.ofNat 32 d19 + BitVec.ofNat 32 d20 + BitVec.ofNat 32 d21 + BitVec.ofNat 32 d22 + BitVec.ofNat 32 d23 + BitVec.ofNat 32 d24 + BitVec.ofNat 32 d25 + BitVec.ofNat 32 d26 + BitVec.ofNat 32 d27 + BitVec.ofNat 32 d28 + BitVec.ofNat 32 d29 + BitVec.ofNat 32 d30 + BitVec.ofNat 32 d31 = BitVec.ofNat 32 (d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 + d9 + d10 + d11 + d12 + d13 + d14 + d15 + d16 + d17 + d18 + d19 + d20 + d21 + d22 + d23 + d24 + d25 + d26 + d27 + d28 + d29 + d30 + d31) := by
  simp only [BitVec.ofNat_add]

/-- The checksum word, as a number. -/
theorem cs64 (S : Nat) (hS : S ≤ 480) :
    BitVec.setWidth 64 (cs (BitVec.ofNat 32 S)) = BitVec.ofNat 64 (16 * (480 - S)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [cs, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq]
  simp only [Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (show S < 4294967296 by omega), Nat.mod_eq_of_lt (show S * 16 < 4294967296 by omega)]
  omega

theorem cs21 (X : Nat) (hX : X < 2 ^ 16) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 X >>> 12 &&& 15#64)) =
      BitVec.ofNat 64 ((X >>> 12) % 16) := by
  have h15 : ∀ x : Nat, x &&& 15 = x % 16 := fun x => Nat.and_two_pow_sub_one_eq_mod x 4
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod, h15]
  rw [Nat.mod_eq_of_lt (show X < 18446744073709551616 by omega)]
  omega

/-- Two adjacent arena pieces are one. -/
theorem heap_merge (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 0x1000000) :
    memRegion (0x230000#64 + BitVec.ofNat 64 a) (b - a) ∗
      memRegion (0x230000#64 + BitVec.ofNat 64 b) (c - b) =
    memRegion (0x230000#64 + BitVec.ofNat 64 a) (c - a) := by
  rw [← memRegion_split' (b := 0x230000#64 + BitVec.ofNat 64 a) (b' := 0x230000#64 + BitVec.ofNat 64 b)
    (n := b - a) (k := c - b) (N := c - a) (by omega) (by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega)]

theorem heap_at (a k : Nat) (_h : a + k < 2 ^ 32) :
    0x230000#64 + BitVec.ofNat 64 a + BitVec.ofNat 64 k = 0x230000#64 + BitVec.ofNat 64 (a + k) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- Three digit cells and the 4 bytes after them are 16 bytes of arena. -/
theorem cells16 (a : Nat) (e0 e1 e2 : BitVec 32) (_h : a + 16 < 2 ^ 32) :
    ((0x230000#64 + BitVec.ofNat 64 a) ↦₃₂ e0) ∗ ((0x230000#64 + BitVec.ofNat 64 a + 4#64) ↦₃₂ e1) ∗
      ((0x230000#64 + BitVec.ofNat 64 a + 8#64) ↦₃₂ e2) ∗
      memRegion (0x230000#64 + BitVec.ofNat 64 a + 12#64) 4 ⊢
    memRegion (0x230000#64 + BitVec.ofNat 64 a) 16 := by
  rw [show (16 : Nat) = 4 + 12 from rfl, memRegion_split _ 4 12 (by decide),
    show (12 : Nat) = 4 + 8 from rfl, memRegion_split _ 4 8 (by decide),
    show (8 : Nat) = 4 + 4 from rfl, memRegion_split _ 4 4 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact sepConj_mono (pointsTo32_entails_memRegion _ _) (sepConj_mono
    (pointsTo32_entails_memRegion _ _) (sepConj_mono (pointsTo32_entails_memRegion _ _) (Entails.refl _)))

/-- The three words of the returned `Vec`. -/
theorem vec24 (v : BitVec 64) :
    memRegion v 24 = ∃∗ w0, ∃∗ w1, ∃∗ w2,
      (v ↦₆₄ w0) ∗ ((v + 8#64) ↦₆₄ w1) ∗ ((v + 16#64) ↦₆₄ w2) := by
  rw [memRegion_uncons v (n := 24) (by decide) (by decide),
    show (24 : Nat) - 8 = 16 from rfl, memRegion_uncons (v + 8#64) (n := 16) (by decide) (by decide),
    show (16 : Nat) - 8 = 8 from rfl,
    memRegion_uncons (v + 8#64 + 8#64) (n := 8) (by decide) (by decide),
    show (8 : Nat) - 8 = 0 from rfl, memRegion_zero]
  try simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd]

/-- The frame closes: the scratch, the 14 words, the callees' 112 bytes. -/
theorem frame_close (S : BitVec 64) (b0 b1 b2 b3 b4 b5 x30 g x24 x23 x22 x21 x20 x19 : BitVec 64) :
    (memRegion (S - 240#64) 128 ∗ ((S - 240#64 + 128#64) ↦₆₄ b0) ∗ ((S - 240#64 + 136#64) ↦₆₄ b1) ∗ ((S - 240#64 + 144#64) ↦₆₄ b2) ∗ ((S - 240#64 + 152#64) ↦₆₄ b3) ∗ ((S - 240#64 + 160#64) ↦₆₄ b4) ∗ ((S - 240#64 + 168#64) ↦₆₄ b5) ∗ ((S - 240#64 + 176#64) ↦₆₄ x30) ∗ ((S - 240#64 + 184#64) ↦₆₄ g) ∗ ((S - 240#64 + 192#64) ↦₆₄ x24) ∗ ((S - 240#64 + 200#64) ↦₆₄ x23) ∗ ((S - 240#64 + 208#64) ↦₆₄ x22) ∗ ((S - 240#64 + 216#64) ↦₆₄ x21) ∗ ((S - 240#64 + 224#64) ↦₆₄ x20) ∗ ((S - 240#64 + 232#64) ↦₆₄ x19)) ∗ stackFrameAt (S - 240#64) 112 ⊢ stackFrameAt S 352 := by
  rw [show stackFrameAt S 352 = (stackFrameAt S 240 ∗ stackFrameAt (S - 240#64) 112)
      from stackFrameAt_split S 240 112, stackFrameAt_eq_memRegion S 240, frame240]
  exact sepConj_mono (sepConj_mono (Entails.refl _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _))))))))))))))) (Entails.refl _)

/-- The digit buffer's spare capacity, as arena from `o + 140`. -/
theorem vec_tail (o cap : Nat) (h : o + 4 * cap < 2 ^ 32) (hc : 35 ≤ cap) :
    memRegion (0x230000#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 140) (4 * cap - 140) =
      memRegion (0x230000#64 + BitVec.ofNat 64 (o + 140)) (o + 4 * cap - (o + 140)) := by
  rw [heap_at o 140 (by omega), show o + 4 * cap - (o + 140) = 4 * cap - 140 by omega]

theorem cells16' (a : Nat) (e0 e1 e2 : BitVec 32) (h : a + 16 < 2 ^ 32) :
    ((0x230000#64 + BitVec.ofNat 64 a) ↦₃₂ e0) ∗ ((0x230000#64 + BitVec.ofNat 64 a + 4#64) ↦₃₂ e1) ∗
      ((0x230000#64 + BitVec.ofNat 64 a + 8#64) ↦₃₂ e2) ∗
      memRegion (0x230000#64 + BitVec.ofNat 64 a + 12#64) 4 ⊢
    memRegion (0x230000#64 + BitVec.ofNat 64 a) (a + 16 - a) := by
  rw [show a + 16 - a = 16 by omega]; exact cells16 a e0 e1 e2 h

theorem junk_at (o g : Nat) :
    memRegion (0x230000#64 + BitVec.ofNat 64 o) g = memRegion (0x230000#64 + BitVec.ofNat 64 o) (o + g - o) := by
  rw [Nat.add_sub_cancel_left]

theorem list32 {α : Type} (L : List α) (h : L.length = 32) :
    ∃ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 : α, L = [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31] := by
  match L, h with
  | [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31], _ => exact ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, rfl⟩

theorem sum_list32 (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 : Nat) :
    [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31].sum = d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 + d9 + d10 + d11 + d12 + d13 + d14 + d15 + d16 + d17 + d18 + d19 + d20 + d21 + d22 + d23 + d24 + d25 + d26 + d27 + d28 + d29 + d30 + d31 := by
  simp only [List.sum_cons, List.sum_nil]; omega

open Harness.Alloc in
theorem r4_bounds (n : Nat) : n ≤ r4 n ∧ r4 n ≤ n + 3 := by unfold r4; omega

open Harness.Alloc in
theorem rnc_bounds (cap : Nat) : 35 ≤ rnc 32 3 cap ∧ rnc 32 3 cap ≤ 2 * cap + 35 := by
  unfold rnc; split <;> split <;> omega

end Harness.Shake.WDig16
