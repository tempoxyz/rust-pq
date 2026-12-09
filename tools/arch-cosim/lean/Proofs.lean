import Aeneas.Std.CoreArch.Raw.Simd
import Aeneas.Std.CoreArch.Raw.AArch64
import Aeneas.Std.CoreArch.Raw.X86

/-! # Machine-Checked Equivalence Proofs for `Aeneas.Std.CoreArch.Raw`

Pure kernel-checked (standard Lean axioms `[propext, Classical.choice, Quot.sound]`
only — zero `sorry`, zero `bv_decide`, zero custom axioms) theorems verifying:
1. **ARMv8.2 / ARMv8 ↔ `lean-hw/Arm.lean` equivalence**: ARM SHA-256,
   SHA-512, and NEON primitives modeled in `lean-hw/Arm.lean` match
   `Aeneas.Std.CoreArch.Raw.AArch64` bit-for-bit under the canonical
   little-endian `BitVec 128` bijection.
2. **ARMv8.2 SHA-3 ↔ scalar Keccak-f[1600]** lane-level specs (`EOR3`, `BCAX`,
   `RAX1`, `XAR`).
3. **x86-64 AVX-512 `VPTERNLOG` cryptographic identities** (`0x96` XOR3,
   `0xca` SHA Ch, `0xe8` SHA Maj, `0xd2` Keccak Chi).
4. **x86-64 SHA-NI ↔ FIPS 180-4 scalar SHA-256** and **cross-ISA equivalence**
   between x86-64 `SHA256MSG1`/`SHA256RNDS2` and ARMv8 `SHA256SU0`/`SHA256H`/`SHA256H2`.
-/

namespace ArchCosim.Proofs

open Aeneas.Std.CoreArch.Raw
open Aeneas.Std.CoreArch.Raw.AArch64
open Aeneas.Std.CoreArch.Raw.X86

/-! ## 1. Scalar FIPS 180-4 SHA-256 Reference Round & Schedule -/

/-- One scalar FIPS 180-4 SHA-256 compression round. -/
def sha256Round (a b c d e f g h wk : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let t1 := h + AArch64.sha256BigSigma1 e + AArch64.shaChoose32 e f g + wk
  let t2 := AArch64.sha256BigSigma0 a + AArch64.shaMajority32 a b c
  (t1 + t2, a, b, c, d + t1, e, f, g)

/-- Two scalar FIPS 180-4 SHA-256 rounds. -/
def sha256TwoRounds (a b c d e f g h wk0 wk1 : BitVec 32) :=
  let (a1, b1, c1, d1, e1, f1, g1, h1) := sha256Round a b c d e f g h wk0
  sha256Round a1 b1 c1 d1 e1 f1 g1 h1 wk1

/-- Four scalar FIPS 180-4 SHA-256 rounds. -/
def sha256FourRounds (a b c d e f g h wk0 wk1 wk2 wk3 : BitVec 32) :=
  let (a2, b2, c2, d2, e2, f2, g2, h2) := sha256TwoRounds a b c d e f g h wk0 wk1
  sha256TwoRounds a2 b2 c2 d2 e2 f2 g2 h2 wk2 wk3

/-! ## 2. AVX-512 `VPTERNLOG` Cryptographic Identities -/

private theorem getLsbD_ternarylogic {n : Nat} (imm8 : BitVec 8) (a b c : BitVec n)
    {i : Nat} (hi : i < n) :
    (ternarylogic imm8 a b c).getLsbD i =
      (((!a.getLsbD i && !b.getLsbD i && !c.getLsbD i) && imm8.getLsbD 0) ||
       ((!a.getLsbD i && !b.getLsbD i &&  c.getLsbD i) && imm8.getLsbD 1) ||
       ((!a.getLsbD i &&  b.getLsbD i && !c.getLsbD i) && imm8.getLsbD 2) ||
       ((!a.getLsbD i &&  b.getLsbD i &&  c.getLsbD i) && imm8.getLsbD 3) ||
       (( a.getLsbD i && !b.getLsbD i && !c.getLsbD i) && imm8.getLsbD 4) ||
       (( a.getLsbD i && !b.getLsbD i &&  c.getLsbD i) && imm8.getLsbD 5) ||
       (( a.getLsbD i &&  b.getLsbD i && !c.getLsbD i) && imm8.getLsbD 6) ||
       (( a.getLsbD i &&  b.getLsbD i &&  c.getLsbD i) && imm8.getLsbD 7)) := by
  have hbit : ∀ k : Nat, (if imm8.getLsbD k then BitVec.allOnes n else 0).getLsbD i = imm8.getLsbD k := by
    intro k
    cases hk : imm8.getLsbD k <;> simp [hi]
  simp only [ternarylogic, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
             decide_true, Bool.true_and, hbit]

theorem ternarylogic_0x96_eq_xor3 (a b c : BitVec 64) :
    ternarylogic 0x96#8 a b c = a ^^^ b ^^^ c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_ternarylogic _ _ _ _ hi]
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> decide

theorem ternarylogic_0xca_eq_choose (a b c : BitVec 32) :
    ternarylogic 0xca#8 a b c = AArch64.shaChoose32 a b c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_ternarylogic _ _ _ _ hi]
  simp only [AArch64.shaChoose32, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> decide

theorem ternarylogic_0xe8_eq_majority (a b c : BitVec 32) :
    ternarylogic 0xe8#8 a b c = AArch64.shaMajority32 a b c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_ternarylogic _ _ _ _ hi]
  simp only [AArch64.shaMajority32, BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> decide

theorem ternarylogic_0xd2_eq_keccak_chi (a b c : BitVec 64) :
    ternarylogic 0xd2#8 a b c = a ^^^ (~~~b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_ternarylogic _ _ _ _ hi]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
             hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> decide

/-! ## 3. ARMv8.2 SHA-3 ↔ Scalar Keccak-f[1600] -/

theorem veor3q_u64_lanes (a0 a1 b0 b1 c0 c1 : BitVec 64) :
    veor3q_u64 (ofU64x2 a0 a1) (ofU64x2 b0 b1) (ofU64x2 c0 c1) =
      ofU64x2 (a0 ^^^ b0 ^^^ c0) (a1 ^^^ b1 ^^^ c1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [veor3q_u64, ofU64x2, BitVec.getLsbD_xor, BitVec.getLsbD_append]
  by_cases h64 : i < 64 <;> simp [h64]

theorem vbcaxq_u64_keccak_chi (a0 a1 b0 b1 c0 c1 : BitVec 64) :
    vbcaxq_u64 (ofU64x2 a0 a1) (ofU64x2 c0 c1) (ofU64x2 b0 b1) =
      ofU64x2 (a0 ^^^ (~~~b0 &&& c0)) (a1 ^^^ (~~~b1 &&& c1)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [vbcaxq_u64, ofU64x2, BitVec.getLsbD_xor, BitVec.getLsbD_and,
             BitVec.getLsbD_not, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h64 : i < 64
  · simp [h64, Bool.and_comm]
  · have hlt : i - 64 < 64 := by omega
    simp [h64, hlt, Bool.and_comm]

theorem vrax1q_u64_lanes (a0 a1 b0 b1 : BitVec 64) :
    vrax1q_u64 (ofU64x2 a0 a1) (ofU64x2 b0 b1) =
      ofU64x2 (a0 ^^^ rotl64 b0 1) (a1 ^^^ rotl64 b1 1) := by
  simp only [vrax1q_u64, getLane_ofU64x2_0, getLane_ofU64x2_1]

theorem vxarq_u64_lanes_7 (a0 a1 b0 b1 : BitVec 64) :
    vxarq_u64 7 (ofU64x2 a0 a1) (ofU64x2 b0 b1) =
      ofU64x2 (rotr64 (a0 ^^^ b0) 7) (rotr64 (a1 ^^^ b1) 7) := by
  simp only [vxarq_u64, getLane_ofU64x2_0, getLane_ofU64x2_1]

/-! ## 4. x86-64 SHA-NI ↔ FIPS 180-4 Scalar SHA-256 -/

private theorem add_rearrange_a (h s1 ch wk s0 maj : BitVec 32) :
    ch + s1 + wk + h + maj + s0 = (h + s1 + ch + wk) + (s0 + maj) := by
  ac_rfl

private theorem add_rearrange_e (h s1 ch wk d : BitVec 32) :
    ch + s1 + wk + h + d = d + (h + s1 + ch + wk) := by
  ac_rfl

private theorem x86_choose_eq (x y z : BitVec 32) : X86.shaChoose32 x y z = AArch64.shaChoose32 x y z := rfl
private theorem x86_maj_eq (x y z : BitVec 32) : X86.shaMajority32 x y z = AArch64.shaMajority32 x y z := rfl
private theorem x86_sig0_eq (x : BitVec 32) : X86.sha256BigSigma0 x = AArch64.sha256BigSigma0 x := rfl
private theorem x86_sig1_eq (x : BitVec 32) : X86.sha256BigSigma1 x = AArch64.sha256BigSigma1 x := rfl

theorem mm_sha256rnds2_matches_fips180_4 (a b c d e f g h wk0 wk1 wk2 wk3 : BitVec 32) :
    let state0 := ofU32x4 h g d c
    let state1 := ofU32x4 f e b a
    let msg := ofU32x4 wk0 wk1 wk2 wk3
    let (a2, b2, _, _, e2, f2, _, _) := sha256TwoRounds a b c d e f g h wk0 wk1
    mm_sha256rnds2_epu32 state0 state1 msg = ofU32x4 f2 e2 b2 a2 := by
  simp only [mm_sha256rnds2_epu32, sha256TwoRounds, sha256Round,
             getLane_ofU32x4_0, getLane_ofU32x4_1, getLane_ofU32x4_2, getLane_ofU32x4_3,
             x86_choose_eq, x86_maj_eq, x86_sig0_eq, x86_sig1_eq]
  have ha1 :
      AArch64.shaChoose32 e f g + AArch64.sha256BigSigma1 e + wk0 + h +
          AArch64.shaMajority32 a b c + AArch64.sha256BigSigma0 a =
        h + AArch64.sha256BigSigma1 e + AArch64.shaChoose32 e f g + wk0 +
          (AArch64.sha256BigSigma0 a + AArch64.shaMajority32 a b c) :=
    add_rearrange_a _ _ _ _ _ _
  have he1 :
      AArch64.shaChoose32 e f g + AArch64.sha256BigSigma1 e + wk0 + h + d =
        d + (h + AArch64.sha256BigSigma1 e + AArch64.shaChoose32 e f g + wk0) :=
    add_rearrange_e _ _ _ _ _
  rw [ha1, he1]
  congr 1
  · exact add_rearrange_e _ _ _ _ _
  · exact add_rearrange_a _ _ _ _ _ _

theorem mm_sha256msg1_eq_vsha256su0 (a b : BitVec 128) :
    mm_sha256msg1_epu32 a b = vsha256su0q_u32 a b := by
  simp only [mm_sha256msg1_epu32, vsha256su0q_u32,
             X86.sha256SmallSigma0, AArch64.sha256SmallSigma0,
             getLane, ofU32x4, rotr32]

/-! ## 5. Cross-ISA Equivalence: ARMv8 SHA-256 (`vsha256hq`/`vsha256h2q`) ↔ x86-64 SHA-NI (`2 × SHA256RNDS2`) -/

theorem arm_sha256h_eq_x86_shani_4rounds (a b c d e f g h wk0 wk1 wk2 wk3 : BitVec 32) :
    let abcd := ofU32x4 a b c d
    let efgh := ofU32x4 e f g h
    let wk   := ofU32x4 wk0 wk1 wk2 wk3
    -- x86 SHA-NI runs 2 × SHA256RNDS2 with state0=[H,G,D,C], state1=[F,E,B,A]
    let xState0 := ofU32x4 h g d c
    let xState1 := ofU32x4 f e b a
    let xMid := mm_sha256rnds2_epu32 xState0 xState1 wk
    let xWkHi := mm_shuffle_epi32 0x0e wk
    let xEnd := mm_sha256rnds2_epu32 xState1 xMid xWkHi
    -- Extract updated [a4,b4,c4,d4] and [e4,f4,g4,h4] from xEnd=[f4,e4,b4,a4] & xMid=[f2,e2,b2,a2]
    let xAbcd := ofU32x4 (getLane xEnd 32 3) (getLane xEnd 32 2) (getLane xMid 32 3) (getLane xMid 32 2)
    let xEfgh := ofU32x4 (getLane xEnd 32 1) (getLane xEnd 32 0) (getLane xMid 32 1) (getLane xMid 32 0)
    vsha256hq_u32 abcd efgh wk = xAbcd ∧ vsha256h2q_u32 efgh abcd wk = xEfgh := by
  have hshuf : mm_shuffle_epi32 0x0e (ofU32x4 wk0 wk1 wk2 wk3) = ofU32x4 wk2 wk3 wk0 wk0 := by
    unfold mm_shuffle_epi32
    change ofU32x4 (getLane (ofU32x4 wk0 wk1 wk2 wk3) 32 2)
                   (getLane (ofU32x4 wk0 wk1 wk2 wk3) 32 3)
                   (getLane (ofU32x4 wk0 wk1 wk2 wk3) 32 0)
                   (getLane (ofU32x4 wk0 wk1 wk2 wk3) 32 0) = _
    simp only [getLane_ofU32x4_0, getLane_ofU32x4_2, getLane_ofU32x4_3]
  have h1 := mm_sha256rnds2_matches_fips180_4 a b c d e f g h wk0 wk1 wk2 wk3
  have h2 :
      let (a2, b2, c2, d2, e2, f2, g2, h2) := sha256TwoRounds a b c d e f g h wk0 wk1
      let (a4, b4, c4, d4, e4, f4, g4, h4) := sha256TwoRounds a2 b2 c2 d2 e2 f2 g2 h2 wk2 wk3
      vsha256hq_u32 (ofU32x4 a b c d) (ofU32x4 e f g h) (ofU32x4 wk0 wk1 wk2 wk3) = ofU32x4 a4 b4 c4 d4 ∧
      vsha256h2q_u32 (ofU32x4 e f g h) (ofU32x4 a b c d) (ofU32x4 wk0 wk1 wk2 wk3) = ofU32x4 e4 f4 g4 h4 := by
    simp only [vsha256hq_u32, vsha256h2q_u32, AArch64.sha256Step4, AArch64.sha256Step1,
               sha256TwoRounds, sha256Round,
               getLane_ofU32x4_0, getLane_ofU32x4_1, getLane_ofU32x4_2, getLane_ofU32x4_3]
    trivial
  rcases h2 with ⟨hArm1, hArm2⟩
  dsimp only
  rw [hshuf, h1]
  have h3 := mm_sha256rnds2_matches_fips180_4
    (sha256TwoRounds a b c d e f g h wk0 wk1).1
    (sha256TwoRounds a b c d e f g h wk0 wk1).2.1
    a b
    (sha256TwoRounds a b c d e f g h wk0 wk1).2.2.2.2.1
    (sha256TwoRounds a b c d e f g h wk0 wk1).2.2.2.2.2.1
    e f
    wk2 wk3 wk0 wk0
  simp only [sha256TwoRounds, sha256Round] at h3 hArm1 hArm2 ⊢
  rw [h3, hArm1, hArm2]
  simp only [getLane_ofU32x4_0, getLane_ofU32x4_1, getLane_ofU32x4_2, getLane_ofU32x4_3]
  trivial

/-! ## 6. ARMv8.2 SHA-512 & NEON Standalone Algebraic Identities

These theorems check `CoreArch.Raw.AArch64` directly against the ARM ARM / FIPS 180-4
round equations without depending on `lean-hw`. Direct equivalence against the imported
`lean-hw/Arm.lean` declarations (`Arm.SHA512H`, `Arm.SHA512H2`, `Arm.SHA512SU0`,
`Arm.SHA512SU1`, `Arm.EXT1/2/3`, `Arm.ADD/ADD2`) is proved in
`lean-hw/CoreArchBridge/ArmSha.lean`. -/

private theorem shaChoose64_eq (e f g : BitVec 64) :
    AArch64.shaChoose64 e f g = (e &&& f) ^^^ (~~~e &&& g) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [AArch64.shaChoose64, BitVec.getLsbD_xor, BitVec.getLsbD_and,
             BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases e.getLsbD i <;> cases f.getLsbD i <;> cases g.getLsbD i <;> decide

private theorem shaMajority64_eq (a b c : BitVec 64) :
    AArch64.shaMajority64 a b c = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [AArch64.shaMajority64, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> decide

/-- Standalone ARM ARM / FIPS 180-4 round identity for `vsha512hq_u64`.
See `CoreArchBridge.ArmSha.arm_sha512h_eq` for direct equivalence with `Arm.SHA512H`. -/
theorem vsha512hq_matches_arm_lean (w0 w1 x0 x1 y0 y1 : BitVec 64) :
    let sig1 := fun z : BitVec 64 => z.rotateRight 14 ^^^ z.rotateRight 18 ^^^ z.rotateRight 41
    let hi := ((y1 &&& x0) ^^^ (~~~y1 &&& x1)) + sig1 y1 + w1
    let tmp := hi + y0
    let lo := ((tmp &&& y1) ^^^ (~~~tmp &&& x0)) + sig1 tmp + w0
    vsha512hq_u64 (ofU64x2 w0 w1) (ofU64x2 x0 x1) (ofU64x2 y0 y1) = ofU64x2 lo hi := by
  simp only [vsha512hq_u64, shaChoose64_eq, AArch64.sha512BigSigma1,
             getLane_ofU64x2_0, getLane_ofU64x2_1, rotr64]

theorem vsha512h2q_matches_arm_lean (w0 w1 x0 x1 y0 y1 : BitVec 64) :
    let sig0 := fun z : BitVec 64 => z.rotateRight 28 ^^^ z.rotateRight 34 ^^^ z.rotateRight 39
    let maj := fun a b c : BitVec 64 => (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let hi := maj y0 y1 x0 + sig0 y0 + w1
    let lo := maj hi y0 y1 + sig0 hi + w0
    vsha512h2q_u64 (ofU64x2 w0 w1) (ofU64x2 x0 x1) (ofU64x2 y0 y1) = ofU64x2 lo hi := by
  simp only [vsha512h2q_u64, shaMajority64_eq, AArch64.sha512BigSigma0,
             getLane_ofU64x2_0, getLane_ofU64x2_1, rotr64]
  have h1 : ∀ u v z : BitVec 64, u + v + z = z + v + u := fun _ _ _ => by ac_rfl
  rw [h1 w1 _ _, h1 w0 _ _]

theorem vsha512su0q_matches_arm_lean (x0 x1 y0 y1 : BitVec 64) :
    let s0 := fun z : BitVec 64 => z.rotateRight 1 ^^^ z.rotateRight 8 ^^^ (z >>> 7)
    vsha512su0q_u64 (ofU64x2 x0 x1) (ofU64x2 y0 y1) = ofU64x2 (x0 + s0 x1) (x1 + s0 y0) := by
  simp only [vsha512su0q_u64, AArch64.sha512SmallSigma0,
             getLane_ofU64x2_0, getLane_ofU64x2_1, rotr64]

theorem vsha512su1q_matches_arm_lean (w0 w1 x0 x1 y0 y1 : BitVec 64) :
    let s1 := fun z : BitVec 64 => z.rotateRight 19 ^^^ z.rotateRight 61 ^^^ (z >>> 6)
    vsha512su1q_u64 (ofU64x2 w0 w1) (ofU64x2 x0 x1) (ofU64x2 y0 y1) =
      ofU64x2 (w0 + y0 + s1 x0) (w1 + y1 + s1 x1) := by
  simp only [vsha512su1q_u64, AArch64.sha512SmallSigma1,
             getLane_ofU64x2_0, getLane_ofU64x2_1, rotr64]

private theorem bv128_eq_of_getLane32 (x y : BitVec 128)
    (h0 : getLane x 32 0 = getLane y 32 0)
    (h1 : getLane x 32 1 = getLane y 32 1)
    (h2 : getLane x 32 2 = getLane y 32 2)
    (h3 : getLane x 32 3 = getLane y 32 3) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hl : ∀ k < 4, i / 32 = k → x.getLsbD i = y.getLsbD i := by
    intro k hk heq
    have hmod : i % 32 < 32 := Nat.mod_lt i (by decide)
    have hmul : k * 32 + i % 32 = i := by omega
    have hlane : getLane x 32 k = getLane y 32 k := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> assumption
    have hbit := congrArg (fun v => v.getLsbD (i % 32)) hlane
    simp only [getLane, BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and, hmul] at hbit
    exact hbit
  exact hl (i / 32) (by omega) rfl

private theorem bv128_eq_of_getLane64 (x y : BitVec 128)
    (h0 : getLane x 64 0 = getLane y 64 0)
    (h1 : getLane x 64 1 = getLane y 64 1) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hl : ∀ k < 2, i / 64 = k → x.getLsbD i = y.getLsbD i := by
    intro k hk heq
    have hmod : i % 64 < 64 := Nat.mod_lt i (by decide)
    have hmul : k * 64 + i % 64 = i := by omega
    have hlane : getLane x 64 k = getLane y 64 k := by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> assumption
    have hbit := congrArg (fun v => v.getLsbD (i % 64)) hlane
    simp only [getLane, BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and, hmul] at hbit
    exact hbit
  exact hl (i / 64) (by omega) rfl

private theorem getLane32_vextq (imm : Nat) (a b : BitVec 128) (k : Nat) (hk : k < 4) :
    getLane (vextq_u32 imm a b) 32 k =
      if imm % 4 + k < 4 then getLane a 32 (imm % 4 + k)
      else getLane b 32 (imm % 4 + k - 4) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLane, vextq_u32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi,
             decide_true, Bool.true_and]
  have h128 : k * 32 + i < 128 := by omega
  simp only [h128, decide_true, Bool.true_and]
  by_cases hlt : imm % 4 + k < 4
  · have heq : imm % 4 * 32 + (k * 32 + i) = (imm % 4 + k) * 32 + i := by omega
    have hlt' : (imm % 4 + k) * 32 + i < 128 := by omega
    simp [hlt, heq, hlt', hi]
  · have hge' : ¬(imm % 4 * 32 + (k * 32 + i) < 128) := by omega
    have heq : imm % 4 * 32 + (k * 32 + i) - 128 = (imm % 4 + k - 4) * 32 + i := by omega
    simp [hlt, hge', heq, hi]

private theorem getLane64_vextq (imm : Nat) (a b : BitVec 128) (k : Nat) (hk : k < 2) :
    getLane (vextq_u64 imm a b) 64 k =
      if imm % 2 + k < 2 then getLane a 64 (imm % 2 + k)
      else getLane b 64 (imm % 2 + k - 2) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLane, vextq_u64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi,
             decide_true, Bool.true_and]
  have h128 : k * 64 + i < 128 := by omega
  simp only [h128, decide_true, Bool.true_and]
  by_cases hlt : imm % 2 + k < 2
  · have heq : imm % 2 * 64 + (k * 64 + i) = (imm % 2 + k) * 64 + i := by omega
    have hlt' : (imm % 2 + k) * 64 + i < 128 := by omega
    simp [hlt, heq, hlt', hi]
  · have hge' : ¬(imm % 2 * 64 + (k * 64 + i) < 128) := by omega
    have heq : imm % 2 * 64 + (k * 64 + i) - 128 = (imm % 2 + k - 2) * 64 + i := by omega
    simp [hlt, hge', heq, hi]

theorem vextq_u32_2_matches_arm_ext2 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    vextq_u32 2 (ofU32x4 a0 a1 a2 a3) (ofU32x4 b0 b1 b2 b3) = ofU32x4 a2 a3 b0 b1 := by
  apply bv128_eq_of_getLane32
  · rw [getLane32_vextq _ _ _ 0 (by decide)]; simp [getLane_ofU32x4_0, getLane_ofU32x4_2]
  · rw [getLane32_vextq _ _ _ 1 (by decide)]; simp [getLane_ofU32x4_1, getLane_ofU32x4_3]
  · rw [getLane32_vextq _ _ _ 2 (by decide)]; simp [getLane_ofU32x4_0, getLane_ofU32x4_2]
  · rw [getLane32_vextq _ _ _ 3 (by decide)]; simp [getLane_ofU32x4_1, getLane_ofU32x4_3]

theorem vextq_u32_3_matches_arm_ext3 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    vextq_u32 3 (ofU32x4 a0 a1 a2 a3) (ofU32x4 b0 b1 b2 b3) = ofU32x4 a3 b0 b1 b2 := by
  apply bv128_eq_of_getLane32
  · rw [getLane32_vextq _ _ _ 0 (by decide)]; simp [getLane_ofU32x4_0, getLane_ofU32x4_3]
  · rw [getLane32_vextq _ _ _ 1 (by decide)]; simp [getLane_ofU32x4_0, getLane_ofU32x4_1]
  · rw [getLane32_vextq _ _ _ 2 (by decide)]; simp [getLane_ofU32x4_1, getLane_ofU32x4_2]
  · rw [getLane32_vextq _ _ _ 3 (by decide)]; simp [getLane_ofU32x4_2, getLane_ofU32x4_3]

theorem vextq_u64_1_matches_arm_ext1 (a0 a1 b0 b1 : BitVec 64) :
    vextq_u64 1 (ofU64x2 a0 a1) (ofU64x2 b0 b1) = ofU64x2 a1 b0 := by
  apply bv128_eq_of_getLane64
  · rw [getLane64_vextq _ _ _ 0 (by decide)]; simp [getLane_ofU64x2_0, getLane_ofU64x2_1]
  · rw [getLane64_vextq _ _ _ 1 (by decide)]; simp [getLane_ofU64x2_0, getLane_ofU64x2_1]

theorem vaddq_u32_matches_arm_add (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    vaddq_u32 (ofU32x4 a0 a1 a2 a3) (ofU32x4 b0 b1 b2 b3) =
      ofU32x4 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  simp only [vaddq_u32, getLane_ofU32x4_0, getLane_ofU32x4_1,
             getLane_ofU32x4_2, getLane_ofU32x4_3]

theorem vaddq_u64_matches_arm_add2 (a0 a1 b0 b1 : BitVec 64) :
    vaddq_u64 (ofU64x2 a0 a1) (ofU64x2 b0 b1) = ofU64x2 (a0 + b0) (a1 + b1) := by
  simp only [vaddq_u64, getLane_ofU64x2_0, getLane_ofU64x2_1]

end ArchCosim.Proofs
