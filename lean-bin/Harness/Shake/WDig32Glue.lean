/-
Glue for `wots_digits::<32>`: the frame's pieces, the digit buffer as 64 cells, the checksum
registers as numbers.
-/
import Harness.Shake.WDig32Tail
import Harness.Shake.WDig32Spec
import Harness.Shake.WDig16Glue
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Fpk16
open Harness.Shake.WDig16 (enc_cons heap_at)

namespace Harness.Shake.WDig32

arm64_proof_prelude

/-- The 368-byte frame: the checksum scratch, then 14 words. -/
theorem frame368 (p : BitVec 64) : memRegion p 368 =
    (memRegion p 256 ∗
      memRegion (p + 256#64) 8 ∗
      memRegion (p + 264#64) 8 ∗
      memRegion (p + 272#64) 8 ∗
      memRegion (p + 280#64) 8 ∗
      memRegion (p + 288#64) 8 ∗
      memRegion (p + 296#64) 8 ∗
      memRegion (p + 304#64) 8 ∗
      memRegion (p + 312#64) 8 ∗
      memRegion (p + 320#64) 8 ∗
      memRegion (p + 328#64) 8 ∗
      memRegion (p + 336#64) 8 ∗
      memRegion (p + 344#64) 8 ∗
      memRegion (p + 352#64) 8 ∗
      memRegion (p + 360#64) 8) := by
  rw [memRegion_split (p) 256 112 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 256#64) 8 104 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 264#64) 8 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 272#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 280#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 288#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 296#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 304#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 312#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 320#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 328#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 336#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 344#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 352#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- The checksum scratch as 32 words. -/
theorem region256 (p : BitVec 64) : memRegion p 256 =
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
      memRegion (p + 120#64) 8 ∗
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
      memRegion (p + 232#64) 8 ∗
      memRegion (p + 240#64) 8 ∗
      memRegion (p + 248#64) 8) := by
  rw [memRegion_split (p) 8 248 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 8#64) 8 240 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 16#64) 8 232 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 24#64) 8 224 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 32#64) 8 216 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 40#64) 8 208 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 48#64) 8 200 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 56#64) 8 192 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 64#64) 8 184 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 72#64) 8 176 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 80#64) 8 168 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 88#64) 8 160 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 96#64) 8 152 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 104#64) 8 144 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 112#64) 8 136 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 120#64) 8 128 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 128#64) 8 120 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 136#64) 8 112 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 144#64) 8 104 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 152#64) 8 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 160#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 168#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 176#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 184#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 192#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 200#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 208#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 216#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 224#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 232#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (p + 240#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- 64 digits as the cells `block` reads. -/
theorem enc64 (p : BitVec 64) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 d32 d33 d34 d35 d36 d37 d38 d39 d40 d41 d42 d43 d44 d45 d46 d47 d48 d49 d50 d51 d52 d53 d54 d55 d56 d57 d58 d59 d60 d61 d62 d63 : Nat) :
    (p ↦ₛ enc [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36, d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55, d56, d57, d58, d59, d60, d61, d62, d63]) = Digs p (BitVec.ofNat 32 d0) (BitVec.ofNat 32 d1) (BitVec.ofNat 32 d2) (BitVec.ofNat 32 d3) (BitVec.ofNat 32 d4) (BitVec.ofNat 32 d5) (BitVec.ofNat 32 d6) (BitVec.ofNat 32 d7) (BitVec.ofNat 32 d8) (BitVec.ofNat 32 d9) (BitVec.ofNat 32 d10) (BitVec.ofNat 32 d11) (BitVec.ofNat 32 d12) (BitVec.ofNat 32 d13) (BitVec.ofNat 32 d14) (BitVec.ofNat 32 d15) (BitVec.ofNat 32 d16) (BitVec.ofNat 32 d17) (BitVec.ofNat 32 d18) (BitVec.ofNat 32 d19) (BitVec.ofNat 32 d20) (BitVec.ofNat 32 d21) (BitVec.ofNat 32 d22) (BitVec.ofNat 32 d23) (BitVec.ofNat 32 d24) (BitVec.ofNat 32 d25) (BitVec.ofNat 32 d26) (BitVec.ofNat 32 d27) (BitVec.ofNat 32 d28) (BitVec.ofNat 32 d29) (BitVec.ofNat 32 d30) (BitVec.ofNat 32 d31) (BitVec.ofNat 32 d32) (BitVec.ofNat 32 d33) (BitVec.ofNat 32 d34) (BitVec.ofNat 32 d35) (BitVec.ofNat 32 d36) (BitVec.ofNat 32 d37) (BitVec.ofNat 32 d38) (BitVec.ofNat 32 d39) (BitVec.ofNat 32 d40) (BitVec.ofNat 32 d41) (BitVec.ofNat 32 d42) (BitVec.ofNat 32 d43) (BitVec.ofNat 32 d44) (BitVec.ofNat 32 d45) (BitVec.ofNat 32 d46) (BitVec.ofNat 32 d47) (BitVec.ofNat 32 d48) (BitVec.ofNat 32 d49) (BitVec.ofNat 32 d50) (BitVec.ofNat 32 d51) (BitVec.ofNat 32 d52) (BitVec.ofNat 32 d53) (BitVec.ofNat 32 d54) (BitVec.ofNat 32 d55) (BitVec.ofNat 32 d56) (BitVec.ofNat 32 d57) (BitVec.ofNat 32 d58) (BitVec.ofNat 32 d59) (BitVec.ofNat 32 d60) (BitVec.ofNat 32 d61) (BitVec.ofNat 32 d62) (BitVec.ofNat 32 d63) := by
  simp only [enc_cons, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [enc, List.flatMap_nil, pointsToBytes_nil, sepConj_emp]

theorem sum64 (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 d32 d33 d34 d35 d36 d37 d38 d39 d40 d41 d42 d43 d44 d45 d46 d47 d48 d49 d50 d51 d52 d53 d54 d55 d56 d57 d58 d59 d60 d61 d62 d63 : Nat) :
    BitVec.ofNat 32 d0 + BitVec.ofNat 32 d1 + BitVec.ofNat 32 d2 + BitVec.ofNat 32 d3 + BitVec.ofNat 32 d4 + BitVec.ofNat 32 d5 + BitVec.ofNat 32 d6 + BitVec.ofNat 32 d7 + BitVec.ofNat 32 d8 + BitVec.ofNat 32 d9 + BitVec.ofNat 32 d10 + BitVec.ofNat 32 d11 + BitVec.ofNat 32 d12 + BitVec.ofNat 32 d13 + BitVec.ofNat 32 d14 + BitVec.ofNat 32 d15 + BitVec.ofNat 32 d16 + BitVec.ofNat 32 d17 + BitVec.ofNat 32 d18 + BitVec.ofNat 32 d19 + BitVec.ofNat 32 d20 + BitVec.ofNat 32 d21 + BitVec.ofNat 32 d22 + BitVec.ofNat 32 d23 + BitVec.ofNat 32 d24 + BitVec.ofNat 32 d25 + BitVec.ofNat 32 d26 + BitVec.ofNat 32 d27 + BitVec.ofNat 32 d28 + BitVec.ofNat 32 d29 + BitVec.ofNat 32 d30 + BitVec.ofNat 32 d31 + BitVec.ofNat 32 d32 + BitVec.ofNat 32 d33 + BitVec.ofNat 32 d34 + BitVec.ofNat 32 d35 + BitVec.ofNat 32 d36 + BitVec.ofNat 32 d37 + BitVec.ofNat 32 d38 + BitVec.ofNat 32 d39 + BitVec.ofNat 32 d40 + BitVec.ofNat 32 d41 + BitVec.ofNat 32 d42 + BitVec.ofNat 32 d43 + BitVec.ofNat 32 d44 + BitVec.ofNat 32 d45 + BitVec.ofNat 32 d46 + BitVec.ofNat 32 d47 + BitVec.ofNat 32 d48 + BitVec.ofNat 32 d49 + BitVec.ofNat 32 d50 + BitVec.ofNat 32 d51 + BitVec.ofNat 32 d52 + BitVec.ofNat 32 d53 + BitVec.ofNat 32 d54 + BitVec.ofNat 32 d55 + BitVec.ofNat 32 d56 + BitVec.ofNat 32 d57 + BitVec.ofNat 32 d58 + BitVec.ofNat 32 d59 + BitVec.ofNat 32 d60 + BitVec.ofNat 32 d61 + BitVec.ofNat 32 d62 + BitVec.ofNat 32 d63 = BitVec.ofNat 32 (d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 + d9 + d10 + d11 + d12 + d13 + d14 + d15 + d16 + d17 + d18 + d19 + d20 + d21 + d22 + d23 + d24 + d25 + d26 + d27 + d28 + d29 + d30 + d31 + d32 + d33 + d34 + d35 + d36 + d37 + d38 + d39 + d40 + d41 + d42 + d43 + d44 + d45 + d46 + d47 + d48 + d49 + d50 + d51 + d52 + d53 + d54 + d55 + d56 + d57 + d58 + d59 + d60 + d61 + d62 + d63) := by
  simp only [BitVec.ofNat_add]

/-- The checksum word, as a number. -/
theorem cs64 (S : Nat) (hS : S ≤ 960) :
    BitVec.setWidth 64 (cs (BitVec.ofNat 32 S)) = BitVec.ofNat 64 (960 - S) := by
  apply BitVec.eq_of_toNat_eq
  simp only [cs, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (show S < 4294967296 by omega)]
  omega

/-- The first checksum digit, `(X >> 8) & 15`, as a number. -/
theorem cs21 (X : Nat) (hX : X < 2 ^ 16) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 X >>> 8 &&& 15#64)) =
      BitVec.ofNat 64 ((X >>> 8) % 16) := by
  have h15 : ∀ x : Nat, x &&& 15 = x % 16 := fun x => Nat.and_two_pow_sub_one_eq_mod x 4
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod, h15]
  rw [Nat.mod_eq_of_lt (show X < 18446744073709551616 by omega)]
  omega

/-- The binary's checksum digits are the spec's: `16·Y` read from bit 12 is `Y` read from bit 8. -/
theorem sh4 (Y : Nat) : ((16 * Y) >>> 12) % 16 = (Y >>> 8) % 16 ∧ ((16 * Y) >>> 8) % 16 = (Y >>> 4) % 16 ∧
    ((16 * Y) >>> 4) % 16 = Y % 16 := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]
  omega

/-- The frame closes: the scratch, the 14 words, the callees' 112 bytes. -/
theorem frame_close (S : BitVec 64) (b0 b1 b2 b3 b4 b5 x29 x30 x24 x23 x22 x21 x20 x19 : BitVec 64) :
    (memRegion (S - 368#64) 256 ∗ ((S - 368#64 + 256#64) ↦₆₄ b0) ∗ ((S - 368#64 + 264#64) ↦₆₄ b1) ∗ ((S - 368#64 + 272#64) ↦₆₄ b2) ∗ ((S - 368#64 + 280#64) ↦₆₄ b3) ∗ ((S - 368#64 + 288#64) ↦₆₄ b4) ∗ ((S - 368#64 + 296#64) ↦₆₄ b5) ∗ ((S - 368#64 + 304#64) ↦₆₄ x29) ∗ ((S - 368#64 + 312#64) ↦₆₄ x30) ∗ ((S - 368#64 + 320#64) ↦₆₄ x24) ∗ ((S - 368#64 + 328#64) ↦₆₄ x23) ∗ ((S - 368#64 + 336#64) ↦₆₄ x22) ∗ ((S - 368#64 + 344#64) ↦₆₄ x21) ∗ ((S - 368#64 + 352#64) ↦₆₄ x20) ∗ ((S - 368#64 + 360#64) ↦₆₄ x19)) ∗ stackFrameAt (S - 368#64) 112 ⊢ stackFrameAt S 480 := by
  rw [show stackFrameAt S 480 = (stackFrameAt S 368 ∗ stackFrameAt (S - 368#64) 112)
      from stackFrameAt_split S 368 112, stackFrameAt_eq_memRegion S 368, frame368]
  exact sepConj_mono (sepConj_mono (Entails.refl _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _))))))))))))))) (Entails.refl _)

/-- The digit buffer's spare capacity, as arena from `o + 268`. -/
theorem vec_tail (o cap : Nat) (h : o + 4 * cap < 2 ^ 32) (hc : 67 ≤ cap) :
    memRegion (0x230000#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 268) (4 * cap - 268) =
      memRegion (0x230000#64 + BitVec.ofNat 64 (o + 268)) (o + 4 * cap - (o + 268)) := by
  rw [heap_at o 268 (by omega), show o + 4 * cap - (o + 268) = 4 * cap - 268 by omega]

theorem list64 {α : Type} (L : List α) (h : L.length = 64) :
    ∃ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 d32 d33 d34 d35 d36 d37 d38 d39 d40 d41 d42 d43 d44 d45 d46 d47 d48 d49 d50 d51 d52 d53 d54 d55 d56 d57 d58 d59 d60 d61 d62 d63 : α, L = [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36, d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55, d56, d57, d58, d59, d60, d61, d62, d63] := by
  match L, h with
  | d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: d14 :: d15 :: d16 :: d17 :: d18 :: d19 :: d20 :: d21 :: d22 :: d23 :: d24 :: d25 :: d26 :: d27 :: d28 :: d29 :: d30 :: d31 :: d32 :: d33 :: d34 :: d35 :: d36 :: d37 :: d38 :: d39 :: d40 :: d41 :: d42 :: d43 :: d44 :: d45 :: d46 :: d47 :: d48 :: d49 :: d50 :: d51 :: d52 :: d53 :: d54 :: d55 :: d56 :: d57 :: d58 :: d59 :: d60 :: d61 :: d62 :: d63 :: [], _ => exact ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36, d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55, d56, d57, d58, d59, d60, d61, d62, d63, rfl⟩

theorem sum_list64 (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 d32 d33 d34 d35 d36 d37 d38 d39 d40 d41 d42 d43 d44 d45 d46 d47 d48 d49 d50 d51 d52 d53 d54 d55 d56 d57 d58 d59 d60 d61 d62 d63 : Nat) :
    [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36, d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55, d56, d57, d58, d59, d60, d61, d62, d63].sum = d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 + d9 + d10 + d11 + d12 + d13 + d14 + d15 + d16 + d17 + d18 + d19 + d20 + d21 + d22 + d23 + d24 + d25 + d26 + d27 + d28 + d29 + d30 + d31 + d32 + d33 + d34 + d35 + d36 + d37 + d38 + d39 + d40 + d41 + d42 + d43 + d44 + d45 + d46 + d47 + d48 + d49 + d50 + d51 + d52 + d53 + d54 + d55 + d56 + d57 + d58 + d59 + d60 + d61 + d62 + d63 := by
  simp only [List.sum_cons, List.sum_nil]; omega

open Harness.Alloc in
theorem rnc_bounds (cap : Nat) : 67 ≤ rnc 64 3 cap ∧ rnc 64 3 cap ≤ 2 * cap + 67 := by
  unfold rnc; split <;> split <;> omega

end Harness.Shake.WDig32
