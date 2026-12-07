module
public import CoreArchBridge.Helpers
public import Slhdsa.FunsExternal

@[expose] public section

/-! # Machine-Checked Equivalence: `lean-hw/Arm.lean` & `Slhdsa/FunsExternal` ↔ `CoreArch`

Pure kernel-checked proofs (standard Lean axioms only)
verifying that EVERY ARMv8 SHA-256, ARMv8.2 SHA-512, NEON register, and NEON
load/store wrapper in `Arm.lean` and `Slhdsa/FunsExternal.lean` agrees bit-for-bit
with the hardware-cosimulated `Aeneas.Std.CoreArch.Raw.AArch64` & `Raw.Memory`.
-/

namespace CoreArchBridge.ArmSha

open Aeneas.Std
open Aeneas.Std.CoreArch.Raw
open Aeneas.Std.CoreArch.Raw.AArch64
open Aeneas.Std.CoreArch.Raw.Memory

/-! ## Pure Bitwise & Lane Helpers -/

private theorem getLane_extractLsb'_mul {n m w : Nat} (v : BitVec n) (k i : Nat)
    (h : (i + 1) * w ≤ m) :
    getLane (v.extractLsb' (k * w) m) w i = getLane v w (k + i) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hmul : (i + 1) * w = i * w + w := by rw [Nat.add_mul, Nat.one_mul]
  have hlt : i * w + j < m := by omega
  have heq : k * w + (i * w + j) = (k + i) * w + j := by
    rw [Nat.add_mul]; omega
  simp [getLane, hj, hlt, heq]

private theorem choose64_eq (x y z : BitVec 64) :
    (x &&& y) ^^^ (~~~x &&& z) = ((y ^^^ z) &&& x) ^^^ z := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem maj64_eq (x y z : BitVec 64) :
    (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z) = (y &&& z) ||| ((y ||| z) &&& x) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

private theorem maj64_eq' (x y z : BitVec 64) :
    (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z) = (x &&& y) ||| ((x ||| y) &&& z) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

/-! ## 1. All 17 `Arm.lean` Register Primitives ↔ `CoreArch.Raw.AArch64` -/

theorem arm_add_eq (a b : Arm.V) :
    armVToBV (Arm.ADD a b) = vaddq_u32 (armVToBV a) (armVToBV b) := by
  simp [armVToBV, Arm.ADD, vaddq_u32]

theorem arm_orr_eq (a b : Arm.V) :
    armVToBV (Arm.ORR a b) = vorrq_u32 (armVToBV a) (armVToBV b) := by
  apply bv_eq_of_getLane (w := 32) (count := 4) rfl (by decide)
  intro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [armVToBV, Arm.ORR, vorrq_u32, getLane_or]

theorem arm_and_eq (a b : Arm.V) :
    armVToBV (Arm.AND a b) = vandq_u32 (armVToBV a) (armVToBV b) := by
  apply bv_eq_of_getLane (w := 32) (count := 4) rfl (by decide)
  intro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [armVToBV, Arm.AND, vandq_u32, getLane_and]

theorem arm_ushr_eq (a : Arm.V) (n : Nat) :
    armVToBV (Arm.USHR a n) = vshrq_n_u32 n (armVToBV a) := by
  simp [armVToBV, Arm.USHR, vshrq_n_u32]

theorem arm_shl_eq (a : Arm.V) (n : Nat) :
    armVToBV (Arm.SHL a n) = vshlq_n_u32 n (armVToBV a) := by
  simp [armVToBV, Arm.SHL, vshlq_n_u32]

theorem arm_ext2_eq (a b : Arm.V) :
    armVToBV (Arm.EXT2 a b) = vextq_u32 2 (armVToBV a) (armVToBV b) := by
  apply bv_eq_of_getLane (w := 32) (count := 4) rfl (by decide)
  intro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · simp only [armVToBV, Arm.EXT2, vextq_u32, getLane_ofU32x4_0]
    rw [getLane_extractLsb'_mul (w := 32) _ 2 0 (by decide),
        getLane_append_lo _ _ 2 (by decide), getLane_ofU32x4_2]
  · simp only [armVToBV, Arm.EXT2, vextq_u32, getLane_ofU32x4_1]
    rw [getLane_extractLsb'_mul (w := 32) _ 2 1 (by decide),
        getLane_append_lo _ _ 3 (by decide), getLane_ofU32x4_3]
  · simp only [armVToBV, Arm.EXT2, vextq_u32, getLane_ofU32x4_2]
    rw [getLane_extractLsb'_mul (w := 32) _ 2 2 (by decide),
        getLane_append_hi _ _ 4 4 (by decide) (by decide), getLane_ofU32x4_0]
  · simp only [armVToBV, Arm.EXT2, vextq_u32, getLane_ofU32x4_3]
    rw [getLane_extractLsb'_mul (w := 32) _ 2 3 (by decide),
        getLane_append_hi _ _ 5 4 (by decide) (by decide), getLane_ofU32x4_1]

theorem arm_ext3_eq (a b : Arm.V) :
    armVToBV (Arm.EXT3 a b) = vextq_u32 3 (armVToBV a) (armVToBV b) := by
  apply bv_eq_of_getLane (w := 32) (count := 4) rfl (by decide)
  intro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · simp only [armVToBV, Arm.EXT3, vextq_u32, getLane_ofU32x4_0]
    rw [getLane_extractLsb'_mul (w := 32) _ 3 0 (by decide),
        getLane_append_lo _ _ 3 (by decide), getLane_ofU32x4_3]
  · simp only [armVToBV, Arm.EXT3, vextq_u32, getLane_ofU32x4_1]
    rw [getLane_extractLsb'_mul (w := 32) _ 3 1 (by decide),
        getLane_append_hi _ _ 4 4 (by decide) (by decide), getLane_ofU32x4_0]
  · simp only [armVToBV, Arm.EXT3, vextq_u32, getLane_ofU32x4_2]
    rw [getLane_extractLsb'_mul (w := 32) _ 3 2 (by decide),
        getLane_append_hi _ _ 5 4 (by decide) (by decide), getLane_ofU32x4_1]
  · simp only [armVToBV, Arm.EXT3, vextq_u32, getLane_ofU32x4_3]
    rw [getLane_extractLsb'_mul (w := 32) _ 3 3 (by decide),
        getLane_append_hi _ _ 6 4 (by decide) (by decide), getLane_ofU32x4_2]

theorem arm_sha256su0_eq (d n : Arm.V) :
    armVToBV (Arm.SHA256SU0 d n) = vsha256su0q_u32 (armVToBV d) (armVToBV n) := by
  simp only [armVToBV, Arm.SHA256SU0, Arm.ROR, Arm.LSR,
             vsha256su0q_u32, AArch64.sha256SmallSigma0, rotr32,
             getLane_ofU32x4_0, getLane_ofU32x4_1, getLane_ofU32x4_2, getLane_ofU32x4_3]
  congr 1 <;> ac_rfl

theorem arm_sha256su1_eq (d n m : Arm.V) :
    armVToBV (Arm.SHA256SU1 d n m) =
      vsha256su1q_u32 (armVToBV d) (armVToBV n) (armVToBV m) := by
  simp only [armVToBV, Arm.SHA256SU1, Arm.ROR, Arm.LSR,
             vsha256su1q_u32, AArch64.sha256SmallSigma1, rotr32,
             getLane_ofU32x4_0, getLane_ofU32x4_1, getLane_ofU32x4_2, getLane_ofU32x4_3]
  have h0 : (m.e2.rotateRight 17 ^^^ m.e2.rotateRight 19 ^^^ m.e2 >>> 10) + d.e0 + n.e1 =
      d.e0 + n.e1 + (m.e2.rotateRight 17 ^^^ m.e2.rotateRight 19 ^^^ m.e2 >>> 10) := by ac_rfl
  have h1 : (m.e3.rotateRight 17 ^^^ m.e3.rotateRight 19 ^^^ m.e3 >>> 10) + d.e1 + n.e2 =
      d.e1 + n.e2 + (m.e3.rotateRight 17 ^^^ m.e3.rotateRight 19 ^^^ m.e3 >>> 10) := by ac_rfl
  rw [h0, h1]
  congr 1 <;> ac_rfl

private theorem arm_sha256_step_eq (X Y : Arm.V) (w : BitVec 32) :
    (armVToBV (Arm.SHA256hashStep X Y w).1, armVToBV (Arm.SHA256hashStep X Y w).2) =
      sha256Step1 (armVToBV X, armVToBV Y) w := by
  simp only [Arm.SHA256hashStep, Arm.SHAchoose, Arm.SHAmajority,
             Arm.SHAhashSIGMA0, Arm.SHAhashSIGMA1, Arm.ROR,
             sha256Step1, shaChoose32, shaMajority32,
             sha256BigSigma0, sha256BigSigma1, rotr32, armVToBV,
             getLane_ofU32x4_0, getLane_ofU32x4_1, getLane_ofU32x4_2, getLane_ofU32x4_3]
  refine Prod.ext ?_ ?_ <;> (congr 1; ac_rfl)

private theorem arm_sha256_four_eq (X Y W : Arm.V) :
    let (X1, Y1) := Arm.SHA256hashStep X Y W.e0
    let (X2, Y2) := Arm.SHA256hashStep X1 Y1 W.e1
    let (X3, Y3) := Arm.SHA256hashStep X2 Y2 W.e2
    let (X4, Y4) := Arm.SHA256hashStep X3 Y3 W.e3
    (armVToBV X4, armVToBV Y4) = sha256Step4 (armVToBV X) (armVToBV Y) (armVToBV W) := by
  simp only [sha256Step4]
  have hw0 : getLane (armVToBV W) 32 0 = W.e0 := getLane_ofU32x4_0 ..
  have hw1 : getLane (armVToBV W) 32 1 = W.e1 := getLane_ofU32x4_1 ..
  have hw2 : getLane (armVToBV W) 32 2 = W.e2 := getLane_ofU32x4_2 ..
  have hw3 : getLane (armVToBV W) 32 3 = W.e3 := getLane_ofU32x4_3 ..
  rw [hw0, hw1, hw2, hw3, ← arm_sha256_step_eq X Y W.e0,
      ← arm_sha256_step_eq _ _ W.e1, ← arm_sha256_step_eq _ _ W.e2, ← arm_sha256_step_eq _ _ W.e3]

theorem arm_sha256h_eq (d n m : Arm.V) :
    armVToBV (Arm.SHA256H d n m) =
      vsha256hq_u32 (armVToBV d) (armVToBV n) (armVToBV m) := by
  exact congrArg Prod.fst (arm_sha256_four_eq d n m)

theorem arm_sha256h2_eq (d n m : Arm.V) :
    armVToBV (Arm.SHA256H2 d n m) =
      vsha256h2q_u32 (armVToBV d) (armVToBV n) (armVToBV m) := by
  exact congrArg Prod.snd (arm_sha256_four_eq n d m)

theorem arm_add2_eq (a b : Arm.V2) :
    armV2ToBV (Arm.ADD2 a b) = vaddq_u64 (armV2ToBV a) (armV2ToBV b) := by
  simp [armV2ToBV, Arm.ADD2, vaddq_u64]

theorem arm_ext1_eq (a b : Arm.V2) :
    armV2ToBV (Arm.EXT1 a b) = vextq_u64 1 (armV2ToBV a) (armV2ToBV b) := by
  apply bv_eq_of_getLane (w := 64) (count := 2) rfl (by decide)
  intro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · simp only [armV2ToBV, Arm.EXT1, vextq_u64, getLane_ofU64x2_0]
    rw [getLane_extractLsb'_mul (w := 64) _ 1 0 (by decide),
        getLane_append_lo _ _ 1 (by decide), getLane_ofU64x2_1]
  · simp only [armV2ToBV, Arm.EXT1, vextq_u64, getLane_ofU64x2_1]
    rw [getLane_extractLsb'_mul (w := 64) _ 1 1 (by decide),
        getLane_append_hi _ _ 2 2 (by decide) (by decide), getLane_ofU64x2_0]

theorem arm_sha512h_eq (d n m : Arm.V2) :
    armV2ToBV (Arm.SHA512H d n m) =
      vsha512hq_u64 (armV2ToBV d) (armV2ToBV n) (armV2ToBV m) := by
  simp only [armV2ToBV, Arm.SHA512H, Arm.ROR64, vsha512hq_u64,
             sha512BigSigma1, shaChoose64, rotr64,
             getLane_ofU64x2_0, getLane_ofU64x2_1]
  simp only [choose64_eq]

theorem arm_sha512h2_eq (d n m : Arm.V2) :
    armV2ToBV (Arm.SHA512H2 d n m) =
      vsha512h2q_u64 (armV2ToBV d) (armV2ToBV n) (armV2ToBV m) := by
  simp only [armV2ToBV, Arm.SHA512H2, Arm.ROR64, vsha512h2q_u64,
             sha512BigSigma0, shaMajority64, rotr64,
             getLane_ofU64x2_0, getLane_ofU64x2_1]
  have hmod28 : 28 % 64 = 28 := rfl
  have hmod34 : 34 % 64 = 34 := rfl
  have hmod39 : 39 % 64 = 39 := rfl
  simp only [hmod28, hmod34, hmod39]
  have hm1 : (m.e1 &&& m.e0 ||| (m.e1 ||| m.e0) &&& n.e0) =
      (m.e0 &&& m.e1 ||| (m.e0 ||| m.e1) &&& n.e0) := by
    rw [BitVec.and_comm m.e1 m.e0, BitVec.or_comm m.e1 m.e0]
  rw [maj64_eq n.e0 m.e1 m.e0, hm1]
  have h1 : (m.e0 &&& m.e1 ||| (m.e0 ||| m.e1) &&& n.e0) +
        (m.e0.rotateRight 28 ^^^ m.e0.rotateRight 34 ^^^ m.e0.rotateRight 39) + d.e1 =
      d.e1 + (m.e0.rotateRight 28 ^^^ m.e0.rotateRight 34 ^^^ m.e0.rotateRight 39) +
        (m.e0 &&& m.e1 ||| (m.e0 ||| m.e1) &&& n.e0) := by ac_rfl
  rw [h1]
  generalize d.e1 + (m.e0.rotateRight 28 ^^^ m.e0.rotateRight 34 ^^^ m.e0.rotateRight 39) +
      (m.e0 &&& m.e1 ||| (m.e0 ||| m.e1) &&& n.e0) = s
  have hm3 : (s &&& m.e0 ^^^ s &&& m.e1 ^^^ m.e1 &&& m.e0) =
      (s &&& m.e0 ||| (s ||| m.e0) &&& m.e1) := by
    rw [BitVec.and_comm m.e1 m.e0, maj64_eq' s m.e0 m.e1]
  rw [hm3]
  congr 1; ac_rfl

theorem arm_sha512su0_eq (d n : Arm.V2) :
    armV2ToBV (Arm.SHA512SU0 d n) =
      vsha512su0q_u64 (armV2ToBV d) (armV2ToBV n) := by
  simp [armV2ToBV, Arm.SHA512SU0, Arm.ROR64, Arm.LSR64, vsha512su0q_u64,
        sha512SmallSigma0, rotr64]

theorem arm_sha512su1_eq (d n m : Arm.V2) :
    armV2ToBV (Arm.SHA512SU1 d n m) =
      vsha512su1q_u64 (armV2ToBV d) (armV2ToBV n) (armV2ToBV m) := by
  simp only [armV2ToBV, Arm.SHA512SU1, Arm.ROR64, Arm.LSR64, vsha512su1q_u64,
             sha512SmallSigma1, rotr64, getLane_ofU64x2_0, getLane_ofU64x2_1]
  congr 1 <;> ac_rfl

/-! ## 2. `Slhdsa/FunsExternal` ARM NEON Memory Wrappers ↔ `CoreArch.Raw.Memory` -/

private theorem getLane8_ofU64x2 (w0 w1 : BitVec 64) (i : Nat) (hi : i < 16) :
    getLane (ofU64x2 w0 w1) 8 i =
      if i < 8 then getLane w0 8 i else getLane w1 8 (i - 8) := by
  unfold ofU64x2
  by_cases h8 : i < 8
  · rw [getLane_append_lo _ _ i (by omega)]; simp [h8]
  · rw [getLane_append_hi _ _ i 8 (by decide) (by omega)]; simp [h8]

private theorem getLane8_ofU32x4 (w0 w1 w2 w3 : BitVec 32) (i : Nat) (hi : i < 16) :
    getLane (ofU32x4 w0 w1 w2 w3) 8 i =
      if i < 4 then getLane w0 8 i
      else if i < 8 then getLane w1 8 (i - 4)
      else if i < 12 then getLane w2 8 (i - 8)
      else getLane w3 8 (i - 12) := by
  unfold ofU32x4
  by_cases h4 : i < 4
  · rw [getLane_append_lo _ _ i (by omega)]; simp [h4]
  · rw [getLane_append_hi _ _ i 4 (by decide) (by omega)]
    by_cases h8 : i < 8
    · rw [getLane_append_lo _ _ (i - 4) (by omega)]; simp [h4, h8]
    · rw [getLane_append_hi _ _ (i - 4) 4 (by decide) (by omega)]
      by_cases h12 : i < 12
      · rw [getLane_append_lo _ _ (i - 4 - 4) (by omega)]; simp only [h4, h8, h12, ↓reduceIte]; congr 1
      · rw [getLane_append_hi _ _ (i - 4 - 4) 4 (by decide) (by omega)]; simp only [h4, h8, h12, ↓reduceIte]; congr 1

private theorem getLane8_bytes4 (b3 b2 b1 b0 : BitVec 8) (i : Nat) (hi : i < 4) :
    getLane (b3 ++ b2 ++ b1 ++ b0) 8 i = [b0, b1, b2, b3][i]! := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 2 1 (by decide) (by decide), getLane_append_hi _ _ 1 1 (by decide) (by decide),
        getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 3 1 (by decide) (by decide), getLane_append_hi _ _ 2 1 (by decide) (by decide),
        getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_self]; rfl

private theorem getLane8_bytes8 (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 8) (i : Nat) (hi : i < 8) :
    getLane (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) 8 i = [b0, b1, b2, b3, b4, b5, b6, b7][i]! := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 2 1 (by decide) (by decide), getLane_append_hi _ _ 1 1 (by decide) (by decide),
        getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 3 1 (by decide) (by decide), getLane_append_hi _ _ 2 1 (by decide) (by decide),
        getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 4 1 (by decide) (by decide), getLane_append_hi _ _ 3 1 (by decide) (by decide),
        getLane_append_hi _ _ 2 1 (by decide) (by decide), getLane_append_hi _ _ 1 1 (by decide) (by decide),
        getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 5 1 (by decide) (by decide), getLane_append_hi _ _ 4 1 (by decide) (by decide),
        getLane_append_hi _ _ 3 1 (by decide) (by decide), getLane_append_hi _ _ 2 1 (by decide) (by decide),
        getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 6 1 (by decide) (by decide), getLane_append_hi _ _ 5 1 (by decide) (by decide),
        getLane_append_hi _ _ 4 1 (by decide) (by decide), getLane_append_hi _ _ 3 1 (by decide) (by decide),
        getLane_append_hi _ _ 2 1 (by decide) (by decide), getLane_append_hi _ _ 1 1 (by decide) (by decide),
        getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · rw [getLane_append_hi _ _ 7 1 (by decide) (by decide), getLane_append_hi _ _ 6 1 (by decide) (by decide),
        getLane_append_hi _ _ 5 1 (by decide) (by decide), getLane_append_hi _ _ 4 1 (by decide) (by decide),
        getLane_append_hi _ _ 3 1 (by decide) (by decide), getLane_append_hi _ _ 2 1 (by decide) (by decide),
        getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_self]; rfl

private theorem getLane8_readLe64 (buf : List (BitVec 8)) (off i : Nat) (hi : i < 8) :
    getLane (readLe64 buf off) 8 i = buf[off + i]! := by
  rw [readLe64, getLane8_bytes8 _ _ _ _ _ _ _ _ i hi]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem getLane8_readLe128 (buf : List (BitVec 8)) (off i : Nat) (hi : i < 16) :
    getLane (readLe128 buf off) 8 i = buf[off + i]! := by
  rw [readLe128, getLane8_ofU64x2 _ _ i hi]
  split
  · next hlt => exact getLane8_readLe64 buf off i hlt
  · next hge =>
    rw [getLane8_readLe64 buf (off + 8) (i - 8) (by omega)]
    congr 1; omega

/-- `sha256.hw.arm.load_be` matches `vrev32q_u8 (vld1q_u8 buf off)` bit-for-bit. -/
theorem arm_sha256_load_be_eq (b : Slice U8) (at' : Usize)
    (hfeat : Arm.haveSha2 = true) (h1 : 16 ≤ b.length) (h2 : at'.val ≤ b.length - 16) :
    ∃ v, slhdsa.sha256.hw.arm.load_be b at' = .ok v ∧
      vld1q_u8 (u8Bytes b.val) at'.val = some (vrev32q_u8 (armVToBV v)) := by
  have hblen : b.length = b.val.length := rfl
  let g (i : Nat) : BitVec 8 := (b.val[at'.val + i]!).bv
  refine ⟨⟨Arm.beWord (g 0) (g 1) (g 2) (g 3), Arm.beWord (g 4) (g 5) (g 6) (g 7),
           Arm.beWord (g 8) (g 9) (g 10) (g 11), Arm.beWord (g 12) (g 13) (g 14) (g 15)⟩,
          by simp [slhdsa.sha256.hw.arm.load_be, hfeat, h1, h2, g], ?_⟩
  have hlen : at'.val + 16 ≤ (u8Bytes b.val).length := by simp [u8Bytes]; omega
  simp only [vld1q_u8, hlen, ↓reduceIte, Option.some.injEq]
  apply bv_eq_of_getLane (w := 8) (count := 16) rfl (by decide)
  intro ⟨i, hi⟩
  rw [getLane8_readLe128 _ _ i hi, u8Bytes_getElem!]
  unfold vrev32q_u8
  rw [getLane_packLanes _ i hi (by omega)]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
         i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [armVToBV, Arm.beWord, getLane8_ofU32x4, getLane8_bytes4, g]

/-- `sha512.hw.arm.load_be` matches `vrev64q_u8 (vld1q_u8 buf off)` bit-for-bit. -/
theorem arm_sha512_load_be_eq (b : Slice U8) (at' : Usize)
    (hfeat : Arm.haveSha512 = true) (h1 : 16 ≤ b.length) (h2 : at'.val ≤ b.length - 16) :
    ∃ v, slhdsa.sha512.hw.arm.load_be b at' = .ok v ∧
      vld1q_u8 (u8Bytes b.val) at'.val = some (vrev64q_u8 (armV2ToBV v)) := by
  have hblen : b.length = b.val.length := rfl
  let g (i : Nat) : BitVec 8 := (b.val[at'.val + i]!).bv
  refine ⟨⟨Arm.beWord64 (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7),
           Arm.beWord64 (g 8) (g 9) (g 10) (g 11) (g 12) (g 13) (g 14) (g 15)⟩,
          by simp [slhdsa.sha512.hw.arm.load_be, hfeat, h1, h2, g], ?_⟩
  have hlen : at'.val + 16 ≤ (u8Bytes b.val).length := by simp [u8Bytes]; omega
  simp only [vld1q_u8, hlen, ↓reduceIte, Option.some.injEq]
  apply bv_eq_of_getLane (w := 8) (count := 16) rfl (by decide)
  intro ⟨i, hi⟩
  rw [getLane8_readLe128 _ _ i hi, u8Bytes_getElem!]
  unfold vrev64q_u8
  rw [getLane_packLanes _ i hi (by omega)]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
         i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [armV2ToBV, Arm.beWord64, getLane8_ofU64x2, getLane8_bytes8, g]

/-- `sha256.hw.arm.store_be` writes the exact byte buffer produced by `vst1q_u8 buf off (vrev32q_u8 v)`. -/
theorem arm_sha256_store_be_eq (b : Slice U8) (at' : Usize) (v : Arm.V)
    (hfeat : Arm.haveSha2 = true) (h1 : 16 ≤ b.length) (h2 : at'.val ≤ b.length - 16) :
    ∃ out, slhdsa.sha256.hw.arm.store_be b at' v = .ok out ∧
      vst1q_u8 (u8Bytes b.val) at'.val (vrev32q_u8 (armVToBV v)) = some (u8Bytes out.val) := by
  have hblen : b.length = b.val.length := rfl
  refine ⟨b.setSlice! at'.val (slhdsa.sha256.hw.arm.be_bytes v),
          by simp [slhdsa.sha256.hw.arm.store_be, hfeat, h1, h2], ?_⟩
  have hbe : toLeBytes (k := 16) (vrev32q_u8 (armVToBV v)) =
      u8Bytes (slhdsa.sha256.hw.arm.be_bytes v) := by
    apply List.ext_getElem
    · simp [toLeBytes, u8Bytes, slhdsa.sha256.hw.arm.be_bytes, Arm.beBytes]
    · intro i hi1 hi2
      have hi : i < 16 := by simpa [toLeBytes] using hi1
      simp only [toLeBytes, List.getElem_ofFn, u8Bytes, slhdsa.sha256.hw.arm.be_bytes, Arm.beBytes]
      change getLane (vrev32q_u8 (armVToBV v)) 8 i = _
      unfold vrev32q_u8
      rw [getLane_packLanes _ i hi (by omega)]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
             i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [armVToBV, getLane8_ofU32x4 _ _ _ _ _ (by decide)]
        rfl
  have hlen : at'.val + (toLeBytes (k := 16) (vrev32q_u8 (armVToBV v))).length ≤ (u8Bytes b.val).length := by
    simp [toLeBytes, u8Bytes]; omega
  have hmin : min 16 (b.val.length - at'.val) = 16 := by omega
  have hblen16 : (slhdsa.sha256.hw.arm.be_bytes v).length = 16 := by
    simp [slhdsa.sha256.hw.arm.be_bytes, Arm.beBytes]
  rw [vst1q_u8, hbe, writeLeBytes]
  have hlen' : at'.val + (u8Bytes (slhdsa.sha256.hw.arm.be_bytes v)).length ≤ (u8Bytes b.val).length := by
    simp [u8Bytes, hblen16]; omega
  simp only [hlen', ↓reduceIte, Option.some.injEq]
  have hval : (b.setSlice! at'.val (slhdsa.sha256.hw.arm.be_bytes v)).val =
      b.val.take at'.val ++ slhdsa.sha256.hw.arm.be_bytes v ++ b.val.drop (at'.val + 16) := by
    rw [Slice.setSlice!_val, List.setSlice!, hblen16, hmin,
        List.take_of_length_le (l := slhdsa.sha256.hw.arm.be_bytes v) (by simp [hblen16])]
  rw [hval]
  simp [u8Bytes, hblen16]

end CoreArchBridge.ArmSha
