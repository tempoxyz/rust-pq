import Aeneas.Std.CoreArch.Raw.Simd
import Aeneas.Std.CoreArch.Raw.AArch64
import Aeneas.Std.CoreArch.Raw.X86
import Aeneas.Std.CoreArch.Raw.Memory

open Aeneas.Std.CoreArch.Raw
open Aeneas.Std.CoreArch.Raw.AArch64
open Aeneas.Std.CoreArch.Raw.X86
open Aeneas.Std.CoreArch.Raw.Memory

private def hexVal (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

/-- Parse little-endian byte-ordered hex string into `BitVec n`. -/
private def parseLeHex (n : Nat) (s : String) : BitVec n :=
  let chars := s.toList.toArray
  let nBytes := chars.size / 2
  Id.run do
    let mut acc : BitVec n := 0
    for i in [:nBytes] do
      let hi := hexVal chars[2 * i]!
      let lo := hexVal chars[2 * i + 1]!
      let b : BitVec 8 := BitVec.ofNat 8 (hi * 16 + lo)
      acc := acc ||| ((b.zeroExtend n) <<< (i * 8))
    return acc

/-- Format `BitVec (8 * k)` as little-endian byte-ordered lowercase hex. -/
private def formatLeHex {k : Nat} (v : BitVec (8 * k)) : String :=
  Id.run do
    let mut out : Array Char := Array.mkEmpty (2 * k)
    for i in [:k] do
      let b := (v.extractLsb' (i * 8) 8).toNat
      out := out.push (hexDigit (b / 16))
      out := out.push (hexDigit (b % 16))
    return String.ofList out.toList

private def p8   (s : String) : BitVec 8   := parseLeHex 8 s
private def p16  (s : String) : BitVec 16  := parseLeHex 16 s
private def p32  (s : String) : BitVec 32  := parseLeHex 32 s
private def p64  (s : String) : BitVec 64  := parseLeHex 64 s
private def p128 (s : String) : BitVec 128 := parseLeHex 128 s
private def p256 (s : String) : BitVec 256 := parseLeHex 256 s
private def p512 (s : String) : BitVec 512 := parseLeHex 512 s
private def pNat (s : String) : Nat := s.toNat!
private def pInt (s : String) : Int := s.toInt!

private def f16  (v : BitVec 16)  : String := formatLeHex (k := 2)  v
private def f32  (v : BitVec 32)  : String := formatLeHex (k := 4)  v
private def f64  (v : BitVec 64)  : String := formatLeHex (k := 8)  v
private def f128 (v : BitVec 128) : String := formatLeHex (k := 16) v
private def f256 (v : BitVec 256) : String := formatLeHex (k := 32) v
private def f512 (v : BitVec 512) : String := formatLeHex (k := 64) v

private def parseBytesHex (s : String) : List (BitVec 8) :=
  let chars := s.toList.toArray
  let nBytes := chars.size / 2
  Id.run do
    let mut out : Array (BitVec 8) := Array.mkEmpty nBytes
    for i in [:nBytes] do
      let hi := hexVal chars[2 * i]!
      let lo := hexVal chars[2 * i + 1]!
      out := out.push (BitVec.ofNat 8 (hi * 16 + lo))
    return out.toList

private def formatBytesHex (bs : List (BitVec 8)) : String :=
  Id.run do
    let mut out : Array Char := Array.mkEmpty (2 * bs.length)
    for b in bs do
      let v := b.toNat
      out := out.push (hexDigit (v / 16))
      out := out.push (hexDigit (v % 16))
    return String.ofList out.toList

private def liftOpt {α : Type} (f : α → String) : Option α → Except String String
  | some x => .ok (f x)
  | none   => .error "undef (out-of-bounds memory access or invalid gather scale)"

private def evalOp (parts : List String) : Except String String :=
  match parts with
  -- === AArch64 NEON (34) ===
  | ["vaddq_u32", a, b]           => .ok (f128 (vaddq_u32 (p128 a) (p128 b)))
  | ["vaddq_u64", a, b]           => .ok (f128 (vaddq_u64 (p128 a) (p128 b)))
  | ["vandq_u32", a, b]           => .ok (f128 (vandq_u32 (p128 a) (p128 b)))
  | ["vorrq_u32", a, b]           => .ok (f128 (vorrq_u32 (p128 a) (p128 b)))
  | ["veorq_u64", a, b]           => .ok (f128 (veorq_u64 (p128 a) (p128 b)))
  | ["vbicq_u64", a, b]           => .ok (f128 (vbicq_u64 (p128 a) (p128 b)))
  | ["vcreate_u64", a]            => .ok (f64  (vcreate_u64 (p64 a)))
  | ["vdup_n_u8", a]              => .ok (f64  (vdup_n_u8 (p8 a)))
  | ["vdup_n_u64", a]             => .ok (f64  (vdup_n_u64 (p64 a)))
  | ["vdupq_n_u32", a]            => .ok (f128 (vdupq_n_u32 (p32 a)))
  | ["vdupq_n_u64", a]            => .ok (f128 (vdupq_n_u64 (p64 a)))
  | ["vcombine_u8", lo, hi]       => .ok (f128 (vcombine_u8 (p64 lo) (p64 hi)))
  | ["vcombine_u64", lo, hi]      => .ok (f128 (vcombine_u64 (p64 lo) (p64 hi)))
  | ["vget_low_u8", a]            => .ok (f64  (vget_low_u8 (p128 a)))
  | ["vgetq_lane_u64", imm, a]    => .ok (f64  (vgetq_lane_u64 (pNat imm) (p128 a)))
  | ["vsetq_lane_u16", imm, v, a] => .ok (f128 (vsetq_lane_u16 (pNat imm) (p16 v) (p128 a)))
  | ["vsetq_lane_u32", imm, v, a] => .ok (f128 (vsetq_lane_u32 (pNat imm) (p32 v) (p128 a)))
  | ["vextq_u16", imm, a, b]      => .ok (f128 (vextq_u16 (pNat imm) (p128 a) (p128 b)))
  | ["vextq_u32", imm, a, b]      => .ok (f128 (vextq_u32 (pNat imm) (p128 a) (p128 b)))
  | ["vextq_u64", imm, a, b]      => .ok (f128 (vextq_u64 (pNat imm) (p128 a) (p128 b)))
  | ["vrev32q_u8", a]             => .ok (f128 (vrev32q_u8 (p128 a)))
  | ["vrev32q_u16", a]            => .ok (f128 (vrev32q_u16 (p128 a)))
  | ["vrev64q_u8", a]             => .ok (f128 (vrev64q_u8 (p128 a)))
  | ["vshlq_n_u32", n, a]         => .ok (f128 (vshlq_n_u32 (pNat n) (p128 a)))
  | ["vshrq_n_u32", n, a]         => .ok (f128 (vshrq_n_u32 (pNat n) (p128 a)))
  | ["vshlq_n_u64", n, a]         => .ok (f128 (vshlq_n_u64 (pNat n) (p128 a)))
  | ["vsriq_n_u64", n, a, b]      => .ok (f128 (vsriq_n_u64 (pNat n) (p128 a) (p128 b)))
  | ["vreinterpretq_u16_u32", a]  => .ok (f128 (vreinterpretq_u16_u32 (p128 a)))
  | ["vreinterpretq_u16_u64", a]  => .ok (f128 (vreinterpretq_u16_u64 (p128 a)))
  | ["vreinterpretq_u32_u16", a]  => .ok (f128 (vreinterpretq_u32_u16 (p128 a)))
  | ["vreinterpretq_u32_u8", a]   => .ok (f128 (vreinterpretq_u32_u8 (p128 a)))
  | ["vreinterpretq_u64_u8", a]   => .ok (f128 (vreinterpretq_u64_u8 (p128 a)))
  | ["vreinterpretq_u8_u32", a]   => .ok (f128 (vreinterpretq_u8_u32 (p128 a)))
  | ["vreinterpretq_u8_u64", a]   => .ok (f128 (vreinterpretq_u8_u64 (p128 a)))
  -- === AArch64 SHA-2 (8) ===
  | ["vsha256hq_u32", a, b, c]    => .ok (f128 (vsha256hq_u32 (p128 a) (p128 b) (p128 c)))
  | ["vsha256h2q_u32", a, b, c]   => .ok (f128 (vsha256h2q_u32 (p128 a) (p128 b) (p128 c)))
  | ["vsha256su0q_u32", a, b]     => .ok (f128 (vsha256su0q_u32 (p128 a) (p128 b)))
  | ["vsha256su1q_u32", a, b, c]  => .ok (f128 (vsha256su1q_u32 (p128 a) (p128 b) (p128 c)))
  | ["vsha512hq_u64", a, b, c]    => .ok (f128 (vsha512hq_u64 (p128 a) (p128 b) (p128 c)))
  | ["vsha512h2q_u64", a, b, c]   => .ok (f128 (vsha512h2q_u64 (p128 a) (p128 b) (p128 c)))
  | ["vsha512su0q_u64", a, b]     => .ok (f128 (vsha512su0q_u64 (p128 a) (p128 b)))
  | ["vsha512su1q_u64", a, b, c]  => .ok (f128 (vsha512su1q_u64 (p128 a) (p128 b) (p128 c)))
  -- === AArch64 SHA-3 (4) ===
  | ["veor3q_u64", a, b, c]       => .ok (f128 (veor3q_u64 (p128 a) (p128 b) (p128 c)))
  | ["vbcaxq_u64", a, b, c]       => .ok (f128 (vbcaxq_u64 (p128 a) (p128 b) (p128 c)))
  | ["vrax1q_u64", a, b]          => .ok (f128 (vrax1q_u64 (p128 a) (p128 b)))
  | ["vxarq_u64", imm, a, b]      => .ok (f128 (vxarq_u64 (pNat imm) (p128 a) (p128 b)))
  -- === AArch64 NEON Memory Loads & Stores (8) ===
  | ["vld1_u8", buf, off]       => liftOpt f64  (vld1_u8 (parseBytesHex buf) (pNat off))
  | ["vld1q_u8", buf, off]      => liftOpt f128 (vld1q_u8 (parseBytesHex buf) (pNat off))
  | ["vld1q_u32", buf, off]     => liftOpt f128 (vld1q_u32 (parseBytesHex buf) (pNat off))
  | ["vld1q_u64", buf, off]     => liftOpt f128 (vld1q_u64 (parseBytesHex buf) (pNat off))
  | ["vst1_u8", buf, off, v]    => liftOpt formatBytesHex (vst1_u8 (parseBytesHex buf) (pNat off) (p64 v))
  | ["vst1q_u8", buf, off, v]   => liftOpt formatBytesHex (vst1q_u8 (parseBytesHex buf) (pNat off) (p128 v))
  | ["vst1q_u32", buf, off, v]  => liftOpt formatBytesHex (vst1q_u32 (parseBytesHex buf) (pNat off) (p128 v))
  | ["vst1q_u64", buf, off, v]  => liftOpt formatBytesHex (vst1q_u64 (parseBytesHex buf) (pNat off) (p128 v))
  -- === x86 SSE / SSSE3 / SSE4.1 (11) ===
  | ["_mm_set_epi32", e3, e2, e1, e0] => .ok (f128 (mm_set_epi32 (p32 e3) (p32 e2) (p32 e1) (p32 e0)))
  | ["_mm_add_epi32", a, b]           => .ok (f128 (mm_add_epi32 (p128 a) (p128 b)))
  | ["_mm_alignr_epi8", imm, a, b]    => .ok (f128 (mm_alignr_epi8 (pNat imm) (p128 a) (p128 b)))
  | ["_mm_blend_epi16", imm, a, b]    => .ok (f128 (mm_blend_epi16 (pNat imm) (p128 a) (p128 b)))
  | ["_mm_extract_epi32", imm, a]     => .ok (f32  (mm_extract_epi32 (pNat imm) (p128 a)))
  | ["_mm_shuffle_epi32", imm, a]     => .ok (f128 (mm_shuffle_epi32 (pNat imm) (p128 a)))
  | ["_mm_setzero_si128"]             => .ok (f128 mm_setzero_si128)
  | ["_mm_add_epi64", a, b]           => .ok (f128 (mm_add_epi64 (p128 a) (p128 b)))
  | ["_mm_xor_si128", a, b]           => .ok (f128 (mm_xor_si128 (p128 a) (p128 b)))
  | ["_mm_slli_epi64", imm, a]        => .ok (f128 (mm_slli_epi64 (pNat imm) (p128 a)))
  | ["_mm_srli_epi64", imm, a]        => .ok (f128 (mm_srli_epi64 (pNat imm) (p128 a)))
  -- === x86 SHA-NI (3) ===
  | ["_mm_sha256rnds2_epu32", a, b, k] => .ok (f128 (mm_sha256rnds2_epu32 (p128 a) (p128 b) (p128 k)))
  | ["_mm_sha256msg1_epu32", a, b]     => .ok (f128 (mm_sha256msg1_epu32 (p128 a) (p128 b)))
  | ["_mm_sha256msg2_epu32", a, b]     => .ok (f128 (mm_sha256msg2_epu32 (p128 a) (p128 b)))
  -- === x86 AVX2 + AVX-512VL (15) ===
  | ["_mm256_setzero_si256"]              => .ok (f256 mm256_setzero_si256)
  | ["_mm256_set1_epi32", a]              => .ok (f256 (mm256_set1_epi32 (p32 a)))
  | ["_mm256_set_epi32", e7, e6, e5, e4, e3, e2, e1, e0] =>
      .ok (f256 (mm256_set_epi32 (p32 e7) (p32 e6) (p32 e5) (p32 e4) (p32 e3) (p32 e2) (p32 e1) (p32 e0)))
  | ["_mm256_broadcastsi128_si256", a]    => .ok (f256 (mm256_broadcastsi128_si256 (p128 a)))
  | ["_mm256_add_epi32", a, b]            => .ok (f256 (mm256_add_epi32 (p256 a) (p256 b)))
  | ["_mm256_mullo_epi32", a, b]          => .ok (f256 (mm256_mullo_epi32 (p256 a) (p256 b)))
  | ["_mm256_and_si256", a, b]            => .ok (f256 (mm256_and_si256 (p256 a) (p256 b)))
  | ["_mm256_andnot_si256", a, b]         => .ok (f256 (mm256_andnot_si256 (p256 a) (p256 b)))
  | ["_mm256_or_si256", a, b]             => .ok (f256 (mm256_or_si256 (p256 a) (p256 b)))
  | ["_mm256_xor_si256", a, b]            => .ok (f256 (mm256_xor_si256 (p256 a) (p256 b)))
  | ["_mm256_slli_epi32", imm, a]         => .ok (f256 (mm256_slli_epi32 (pInt imm) (p256 a)))
  | ["_mm256_srli_epi32", imm, a]         => .ok (f256 (mm256_srli_epi32 (pInt imm) (p256 a)))
  | ["_mm256_shuffle_epi8", a, b]         => .ok (f256 (mm256_shuffle_epi8 (p256 a) (p256 b)))
  | ["_mm256_set_m128i", hi, lo]          => .ok (f256 (mm256_set_m128i (p128 hi) (p128 lo)))
  | ["_mm256_extracti128_si256", imm, a]  => .ok (f128 (mm256_extracti128_si256 (pNat imm) (p256 a)))
  | ["_mm256_add_epi64", a, b]            => .ok (f256 (mm256_add_epi64 (p256 a) (p256 b)))
  | ["_mm256_slli_epi64", imm, a]         => .ok (f256 (mm256_slli_epi64 (pNat imm) (p256 a)))
  | ["_mm256_srli_epi64", imm, a]         => .ok (f256 (mm256_srli_epi64 (pNat imm) (p256 a)))
  | ["_mm256_alignr_epi8", imm, a, b]     => .ok (f256 (mm256_alignr_epi8 (pNat imm) (p256 a) (p256 b)))
  | ["_mm256_ror_epi32", imm, a]          => .ok (f256 (mm256_ror_epi32 (pNat imm) (p256 a)))
  | ["_mm256_ternarylogic_epi32", imm, a, b, c] =>
      .ok (f256 (mm256_ternarylogic_epi32 (BitVec.ofNat 8 (pNat imm)) (p256 a) (p256 b) (p256 c)))
  -- === x86 AVX-512F + AVX-512BW (34) ===
  | ["_mm512_setzero_si512"]              => .ok (f512 mm512_setzero_si512)
  | ["_mm512_set1_epi32", a]              => .ok (f512 (mm512_set1_epi32 (p32 a)))
  | ["_mm512_set1_epi64", a]              => .ok (f512 (mm512_set1_epi64 (p64 a)))
  | ["_mm512_set_epi32", e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0] =>
      .ok (f512 (mm512_set_epi32 (p32 e15) (p32 e14) (p32 e13) (p32 e12) (p32 e11) (p32 e10) (p32 e9) (p32 e8)
                                 (p32 e7) (p32 e6) (p32 e5) (p32 e4) (p32 e3) (p32 e2) (p32 e1) (p32 e0)))
  | ["_mm512_broadcast_i32x4", a]         => .ok (f512 (mm512_broadcast_i32x4 (p128 a)))
  | ["_mm512_add_epi32", a, b]            => .ok (f512 (mm512_add_epi32 (p512 a) (p512 b)))
  | ["_mm512_add_epi64", a, b]            => .ok (f512 (mm512_add_epi64 (p512 a) (p512 b)))
  | ["_mm512_mullo_epi32", a, b]          => .ok (f512 (mm512_mullo_epi32 (p512 a) (p512 b)))
  | ["_mm512_and_si512", a, b]            => .ok (f512 (mm512_and_si512 (p512 a) (p512 b)))
  | ["_mm512_or_si512", a, b]             => .ok (f512 (mm512_or_si512 (p512 a) (p512 b)))
  | ["_mm512_xor_si512", a, b]            => .ok (f512 (mm512_xor_si512 (p512 a) (p512 b)))
  | ["_mm512_slli_epi32", imm, a]         => .ok (f512 (mm512_slli_epi32 (pNat imm) (p512 a)))
  | ["_mm512_srli_epi32", imm, a]         => .ok (f512 (mm512_srli_epi32 (pNat imm) (p512 a)))
  | ["_mm512_srli_epi64", imm, a]         => .ok (f512 (mm512_srli_epi64 (pNat imm) (p512 a)))
  | ["_mm512_ror_epi32", imm, a]          => .ok (f512 (mm512_ror_epi32 (pNat imm) (p512 a)))
  | ["_mm512_ror_epi64", imm, a]          => .ok (f512 (mm512_ror_epi64 (pNat imm) (p512 a)))
  | ["_mm512_rol_epi64", imm, a]          => .ok (f512 (mm512_rol_epi64 (pNat imm) (p512 a)))
  | ["_mm512_rolv_epi64", a, cnt]         => .ok (f512 (mm512_rolv_epi64 (p512 a) (p512 cnt)))
  | ["_mm512_ternarylogic_epi32", imm, a, b, c] =>
      .ok (f512 (mm512_ternarylogic_epi32 (BitVec.ofNat 8 (pNat imm)) (p512 a) (p512 b) (p512 c)))
  | ["_mm512_ternarylogic_epi64", imm, a, b, c] =>
      .ok (f512 (mm512_ternarylogic_epi64 (BitVec.ofNat 8 (pNat imm)) (p512 a) (p512 b) (p512 c)))
  | ["_mm512_shuffle_epi8", a, b]         => .ok (f512 (mm512_shuffle_epi8 (p512 a) (p512 b)))
  | ["_mm512_permutexvar_epi64", idx, a]  => .ok (f512 (mm512_permutexvar_epi64 (p512 idx) (p512 a)))
  | ["_mm512_permutex2var_epi32", a, idx, b] => .ok (f512 (mm512_permutex2var_epi32 (p512 a) (p512 idx) (p512 b)))
  | ["_mm512_unpacklo_epi32", a, b]       => .ok (f512 (mm512_unpacklo_epi32 (p512 a) (p512 b)))
  | ["_mm512_unpackhi_epi32", a, b]       => .ok (f512 (mm512_unpackhi_epi32 (p512 a) (p512 b)))
  | ["_mm512_unpacklo_epi64", a, b]       => .ok (f512 (mm512_unpacklo_epi64 (p512 a) (p512 b)))
  | ["_mm512_unpackhi_epi64", a, b]       => .ok (f512 (mm512_unpackhi_epi64 (p512 a) (p512 b)))
  | ["_mm512_cmpeq_epi32_mask", a, b]     => .ok (f16  (mm512_cmpeq_epi32_mask (p512 a) (p512 b)))
  | ["_mm512_cmpge_epi32_mask", a, b]     => .ok (f16  (mm512_cmpge_epi32_mask (p512 a) (p512 b)))
  | ["_mm512_cmplt_epu32_mask", a, b]     => .ok (f16  (mm512_cmplt_epu32_mask (p512 a) (p512 b)))
  | ["_mm512_mask_add_epi32", src, k, a, b] => .ok (f512 (mm512_mask_add_epi32 (p512 src) (p16 k) (p512 a) (p512 b)))
  | ["_mm512_mask_sub_epi32", src, k, a, b] => .ok (f512 (mm512_mask_sub_epi32 (p512 src) (p16 k) (p512 a) (p512 b)))
  | ["_mm512_mask_mov_epi32", src, k, a]    => .ok (f512 (mm512_mask_mov_epi32 (p512 src) (p16 k) (p512 a)))
  | ["_mm512_mask_xor_epi64", src, k, a, b] => .ok (f512 (mm512_mask_xor_epi64 (p512 src) (p8 k) (p512 a) (p512 b)))
  | ["_mm512_mask_blend_epi64", k, a, b]    => .ok (f512 (mm512_mask_blend_epi64 (p8 k) (p512 a) (p512 b)))
  -- === x86 AVX2 / AVX-512 Memory Loads, Stores & Gathers (9) ===
  | ["_mm512_loadu_si512", buf, off] =>
      liftOpt f512 (mm512_loadu_si512 (parseBytesHex buf) (pNat off))
  | ["_mm512_maskz_loadu_epi32", k, buf, off] =>
      liftOpt f512 (mm512_maskz_loadu_epi32 (p16 k) (parseBytesHex buf) (pNat off))
  | ["_mm512_maskz_loadu_epi64", k, buf, off] =>
      liftOpt f512 (mm512_maskz_loadu_epi64 (p8 k) (parseBytesHex buf) (pNat off))
  | ["_mm512_mask_storeu_epi64", k, buf, off, v] =>
      liftOpt formatBytesHex (mm512_mask_storeu_epi64 (p8 k) (parseBytesHex buf) (pNat off) (p512 v))
  | ["_mm256_i32gather_epi32", scale, buf, base, vindex] =>
      liftOpt f256 (mm256_i32gather_epi32 (pInt scale) (parseBytesHex buf) (pNat base) (p256 vindex))
  | ["_mm512_i32gather_epi32", scale, vindex, buf, base] =>
      liftOpt f512 (mm512_i32gather_epi32 (pInt scale) (p512 vindex) (parseBytesHex buf) (pNat base))
  | ["_mm512_i32gather_epi64", scale, vindex, buf, base] =>
      liftOpt f512 (mm512_i32gather_epi64 (pInt scale) (p256 vindex) (parseBytesHex buf) (pNat base))
  | ["_mm512_mask_i32gather_epi32", scale, src, k, vindex, buf, base] =>
      liftOpt f512 (mm512_mask_i32gather_epi32 (pInt scale) (p512 src) (p16 k) (p512 vindex) (parseBytesHex buf) (pNat base))
  | ["_mm512_mask_i32gather_epi64", scale, src, k, vindex, buf, base] =>
      liftOpt f512 (mm512_mask_i32gather_epi64 (pInt scale) (p512 src) (p8 k) (p256 vindex) (parseBytesHex buf) (pNat base))
  | other => .error s!"unknown or malformed op: {other}"

partial def serve (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  let trimmed := line.trimAscii.toString
  if !trimmed.isEmpty then
    let parts := trimmed.splitOn " " |>.filter (!·.isEmpty)
    match evalOp parts with
    | .ok res => stdout.putStrLn res
    | .error err =>
      IO.eprintln err
      IO.Process.exit 1
  serve stdin stdout

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  serve stdin stdout
  stdout.flush
