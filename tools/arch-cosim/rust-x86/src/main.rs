#![allow(clippy::all)]
#[cfg(target_arch = "x86_64")]
use core::arch::x86_64::*;
use core::mem::transmute;
use std::io::{self, BufRead, BufWriter, Write};

fn parse_hex<const N: usize>(s: &str) -> [u8; N] {
    let b = s.as_bytes();
    assert_eq!(b.len(), N * 2, "expected {} hex chars, got {}", N * 2, b.len());
    let mut out = [0u8; N];
    let hv = |c: u8| -> u8 {
        match c {
            b'0'..=b'9' => c - b'0',
            b'a'..=b'f' => c - b'a' + 10,
            b'A'..=b'F' => c - b'A' + 10,
            _ => panic!("bad hex char {}", c as char),
        }
    };
    for i in 0..N {
        out[i] = (hv(b[2 * i]) << 4) | hv(b[2 * i + 1]);
    }
    out
}

fn parse_bytes(s: &str) -> Vec<u8> {
    let b = s.as_bytes();
    assert_eq!(b.len() % 2, 0, "odd hex length {}", b.len());
    let hv = |c: u8| -> u8 {
        match c {
            b'0'..=b'9' => c - b'0',
            b'a'..=b'f' => c - b'a' + 10,
            b'A'..=b'F' => c - b'A' + 10,
            _ => panic!("bad hex char {}", c as char),
        }
    };
    let n = b.len() / 2;
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push((hv(b[2 * i]) << 4) | hv(b[2 * i + 1]));
    }
    out
}

fn format_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0xf) as usize] as char);
    }
    s
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn p8(s: &str) -> u8 { parse_hex::<1>(s)[0] }
#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn p16(s: &str) -> u16 { u16::from_le_bytes(parse_hex::<2>(s)) }
#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn p32(s: &str) -> i32 { i32::from_le_bytes(parse_hex::<4>(s)) }
#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn p64(s: &str) -> i64 { i64::from_le_bytes(parse_hex::<8>(s)) }
#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn p128(s: &str) -> __m128i { unsafe { transmute(parse_hex::<16>(s)) } }
#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn p256(s: &str) -> __m256i { unsafe { transmute(parse_hex::<32>(s)) } }
#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn p512(s: &str) -> __m512i { unsafe { transmute(parse_hex::<64>(s)) } }

#[cfg(target_arch = "x86_64")]
fn f16(v: u16) -> String { format_hex(&v.to_le_bytes()) }
#[cfg(target_arch = "x86_64")]
fn f32(v: i32) -> String { format_hex(&v.to_le_bytes()) }
#[cfg(target_arch = "x86_64")]
fn f128(v: __m128i) -> String { format_hex(&unsafe { transmute::<__m128i, [u8; 16]>(v) }) }
#[cfg(target_arch = "x86_64")]
fn f256(v: __m256i) -> String { format_hex(&unsafe { transmute::<__m256i, [u8; 32]>(v) }) }
#[cfg(target_arch = "x86_64")]
fn f512(v: __m512i) -> String { format_hex(&unsafe { transmute::<__m512i, [u8; 64]>(v) }) }

macro_rules! dispatch_const_256 {
    ($imm:expr, |$c:ident| $body:expr) => {{
        macro_rules! arm16 {
            ($base:expr) => {
                match $imm - $base {
                    0 => { const $c: i32 = $base + 0; $body }
                    1 => { const $c: i32 = $base + 1; $body }
                    2 => { const $c: i32 = $base + 2; $body }
                    3 => { const $c: i32 = $base + 3; $body }
                    4 => { const $c: i32 = $base + 4; $body }
                    5 => { const $c: i32 = $base + 5; $body }
                    6 => { const $c: i32 = $base + 6; $body }
                    7 => { const $c: i32 = $base + 7; $body }
                    8 => { const $c: i32 = $base + 8; $body }
                    9 => { const $c: i32 = $base + 9; $body }
                    10 => { const $c: i32 = $base + 10; $body }
                    11 => { const $c: i32 = $base + 11; $body }
                    12 => { const $c: i32 = $base + 12; $body }
                    13 => { const $c: i32 = $base + 13; $body }
                    14 => { const $c: i32 = $base + 14; $body }
                    15 => { const $c: i32 = $base + 15; $body }
                    _ => unreachable!(),
                }
            };
        }
        match $imm & !15 {
            0   => arm16!(0),
            16  => arm16!(16),
            32  => arm16!(32),
            48  => arm16!(48),
            64  => arm16!(64),
            80  => arm16!(80),
            96  => arm16!(96),
            112 => arm16!(112),
            128 => arm16!(128),
            144 => arm16!(144),
            160 => arm16!(160),
            176 => arm16!(176),
            192 => arm16!(192),
            208 => arm16!(208),
            224 => arm16!(224),
            240 => arm16!(240),
            _ => panic!("imm out of 0..255: {}", $imm),
        }
    }};
}

macro_rules! dispatch_const_u32_256 {
    ($imm:expr, |$c:ident| $body:expr) => {{
        macro_rules! arm16 {
            ($base:expr) => {
                match $imm - $base {
                    0 => { const $c: u32 = $base + 0; $body }
                    1 => { const $c: u32 = $base + 1; $body }
                    2 => { const $c: u32 = $base + 2; $body }
                    3 => { const $c: u32 = $base + 3; $body }
                    4 => { const $c: u32 = $base + 4; $body }
                    5 => { const $c: u32 = $base + 5; $body }
                    6 => { const $c: u32 = $base + 6; $body }
                    7 => { const $c: u32 = $base + 7; $body }
                    8 => { const $c: u32 = $base + 8; $body }
                    9 => { const $c: u32 = $base + 9; $body }
                    10 => { const $c: u32 = $base + 10; $body }
                    11 => { const $c: u32 = $base + 11; $body }
                    12 => { const $c: u32 = $base + 12; $body }
                    13 => { const $c: u32 = $base + 13; $body }
                    14 => { const $c: u32 = $base + 14; $body }
                    15 => { const $c: u32 = $base + 15; $body }
                    _ => unreachable!(),
                }
            };
        }
        match $imm & !15 {
            0   => arm16!(0),
            16  => arm16!(16),
            32  => arm16!(32),
            48  => arm16!(48),
            64  => arm16!(64),
            80  => arm16!(80),
            96  => arm16!(96),
            112 => arm16!(112),
            128 => arm16!(128),
            144 => arm16!(144),
            160 => arm16!(160),
            176 => arm16!(176),
            192 => arm16!(192),
            208 => arm16!(208),
            224 => arm16!(224),
            240 => arm16!(240),
            _ => panic!("u32 imm out of 0..255: {}", $imm),
        }
    }};
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sse2,ssse3,sse4.1,sha,avx2,avx512f,avx512bw,avx512vl")]
unsafe fn eval_x86(parts: &[&str]) -> String {
    match parts {
        // SSE / SSSE3 / SSE4.1 (6)
        ["_mm_set_epi32", e3, e2, e1, e0] => f128(_mm_set_epi32(p32(e3), p32(e2), p32(e1), p32(e0))),
        ["_mm_add_epi32", a, b] => f128(_mm_add_epi32(p128(a), p128(b))),
        ["_mm_alignr_epi8", imm, a, b] => {
            let i: i32 = imm.parse().unwrap();
            let (va, vb) = (p128(a), p128(b));
            f128(dispatch_const_256!(i, |C| _mm_alignr_epi8::<C>(va, vb)))
        }
        ["_mm_blend_epi16", imm, a, b] => {
            let i: i32 = imm.parse().unwrap();
            let (va, vb) = (p128(a), p128(b));
            f128(dispatch_const_256!(i, |C| _mm_blend_epi16::<C>(va, vb)))
        }
        ["_mm_extract_epi32", imm, a] => {
            let i: i32 = imm.parse().unwrap();
            let va = p128(a);
            f32(match i & 3 {
                0 => _mm_extract_epi32::<0>(va),
                1 => _mm_extract_epi32::<1>(va),
                2 => _mm_extract_epi32::<2>(va),
                _ => _mm_extract_epi32::<3>(va),
            })
        }
        ["_mm_shuffle_epi32", imm, a] => {
            let i: i32 = imm.parse().unwrap();
            let va = p128(a);
            f128(dispatch_const_256!(i, |C| _mm_shuffle_epi32::<C>(va)))
        }
        ["_mm_setzero_si128"] => f128(_mm_setzero_si128()),
        ["_mm_add_epi64", a, b] => f128(_mm_add_epi64(p128(a), p128(b))),
        ["_mm_xor_si128", a, b] => f128(_mm_xor_si128(p128(a), p128(b))),
        ["_mm_slli_epi64", imm, a] => {
            let i: i32 = imm.parse().unwrap();
            let va = p128(a);
            f128(dispatch_const_256!(i, |C| _mm_slli_epi64::<C>(va)))
        }
        ["_mm_srli_epi64", imm, a] => {
            let i: i32 = imm.parse().unwrap();
            let va = p128(a);
            f128(dispatch_const_256!(i, |C| _mm_srli_epi64::<C>(va)))
        }
        // SHA-NI (3)
        ["_mm_sha256rnds2_epu32", a, b, k] => f128(_mm_sha256rnds2_epu32(p128(a), p128(b), p128(k))),
        ["_mm_sha256msg1_epu32", a, b] => f128(_mm_sha256msg1_epu32(p128(a), p128(b))),
        ["_mm_sha256msg2_epu32", a, b] => f128(_mm_sha256msg2_epu32(p128(a), p128(b))),
        // AVX2 + AVX-512VL 256-bit (15)
        ["_mm256_setzero_si256"] => f256(_mm256_setzero_si256()),
        ["_mm256_set1_epi32", a] => f256(_mm256_set1_epi32(p32(a))),
        ["_mm256_set_epi32", e7, e6, e5, e4, e3, e2, e1, e0] => {
            f256(_mm256_set_epi32(p32(e7), p32(e6), p32(e5), p32(e4), p32(e3), p32(e2), p32(e1), p32(e0)))
        }
        ["_mm256_broadcastsi128_si256", a] => f256(_mm256_broadcastsi128_si256(p128(a))),
        ["_mm256_add_epi32", a, b] => f256(_mm256_add_epi32(p256(a), p256(b))),
        ["_mm256_mullo_epi32", a, b] => f256(_mm256_mullo_epi32(p256(a), p256(b))),
        ["_mm256_and_si256", a, b] => f256(_mm256_and_si256(p256(a), p256(b))),
        ["_mm256_andnot_si256", a, b] => f256(_mm256_andnot_si256(p256(a), p256(b))),
        ["_mm256_or_si256", a, b] => f256(_mm256_or_si256(p256(a), p256(b))),
        ["_mm256_xor_si256", a, b] => f256(_mm256_xor_si256(p256(a), p256(b))),
        ["_mm256_slli_epi32", imm, a] => {
            let i: i32 = imm.parse().unwrap();
            let va = p256(a);
            f256(dispatch_const_256!(i, |C| _mm256_slli_epi32::<C>(va)))
        }
        ["_mm256_srli_epi32", imm, a] => {
            let i: i32 = imm.parse().unwrap();
            let va = p256(a);
            f256(dispatch_const_256!(i, |C| _mm256_srli_epi32::<C>(va)))
        }
        ["_mm256_shuffle_epi8", a, b] => f256(_mm256_shuffle_epi8(p256(a), p256(b))),
        ["_mm256_set_m128i", hi, lo] => f256(_mm256_set_m128i(p128(hi), p128(lo))),
        ["_mm256_extracti128_si256", imm, a] => {
            let i: i32 = imm.parse().unwrap();
            let va = p256(a);
            f128(match i & 1 {
                0 => _mm256_extracti128_si256::<0>(va),
                _ => _mm256_extracti128_si256::<1>(va),
            })
        }
        ["_mm256_add_epi64", a, b] => f256(_mm256_add_epi64(p256(a), p256(b))),
        ["_mm256_slli_epi64", imm, a] => {
            let i: i32 = imm.parse().unwrap();
            let va = p256(a);
            f256(dispatch_const_256!(i, |C| _mm256_slli_epi64::<C>(va)))
        }
        ["_mm256_srli_epi64", imm, a] => {
            let i: i32 = imm.parse().unwrap();
            let va = p256(a);
            f256(dispatch_const_256!(i, |C| _mm256_srli_epi64::<C>(va)))
        }
        ["_mm256_alignr_epi8", imm, a, b] => {
            let i: i32 = imm.parse().unwrap();
            let (va, vb) = (p256(a), p256(b));
            f256(dispatch_const_256!(i, |C| _mm256_alignr_epi8::<C>(va, vb)))
        }
        ["_mm256_ror_epi32", imm, a] => {
            let i: i32 = imm.parse().unwrap();
            let va = p256(a);
            f256(dispatch_const_256!(i, |C| _mm256_ror_epi32::<C>(va)))
        }
        ["_mm256_ternarylogic_epi32", imm, a, b, c] => {
            let i: i32 = imm.parse().unwrap();
            let (va, vb, vc) = (p256(a), p256(b), p256(c));
            f256(dispatch_const_256!(i, |C| _mm256_ternarylogic_epi32::<C>(va, vb, vc)))
        }
        // AVX-512F + AVX-512BW 512-bit (34)
        ["_mm512_setzero_si512"] => f512(_mm512_setzero_si512()),
        ["_mm512_set1_epi32", a] => f512(_mm512_set1_epi32(p32(a))),
        ["_mm512_set1_epi64", a] => f512(_mm512_set1_epi64(p64(a))),
        ["_mm512_set_epi32", e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0] => {
            f512(_mm512_set_epi32(
                p32(e15), p32(e14), p32(e13), p32(e12), p32(e11), p32(e10), p32(e9), p32(e8),
                p32(e7), p32(e6), p32(e5), p32(e4), p32(e3), p32(e2), p32(e1), p32(e0),
            ))
        }
        ["_mm512_broadcast_i32x4", a] => f512(_mm512_broadcast_i32x4(p128(a))),
        ["_mm512_add_epi32", a, b] => f512(_mm512_add_epi32(p512(a), p512(b))),
        ["_mm512_add_epi64", a, b] => f512(_mm512_add_epi64(p512(a), p512(b))),
        ["_mm512_mullo_epi32", a, b] => f512(_mm512_mullo_epi32(p512(a), p512(b))),
        ["_mm512_and_si512", a, b] => f512(_mm512_and_si512(p512(a), p512(b))),
        ["_mm512_or_si512", a, b] => f512(_mm512_or_si512(p512(a), p512(b))),
        ["_mm512_xor_si512", a, b] => f512(_mm512_xor_si512(p512(a), p512(b))),
        ["_mm512_slli_epi32", imm, a] => {
            let i: u32 = imm.parse().unwrap();
            let va = p512(a);
            f512(dispatch_const_u32_256!(i, |C| _mm512_slli_epi32::<C>(va)))
        }
        ["_mm512_srli_epi32", imm, a] => {
            let i: u32 = imm.parse().unwrap();
            let va = p512(a);
            f512(dispatch_const_u32_256!(i, |C| _mm512_srli_epi32::<C>(va)))
        }
        ["_mm512_srli_epi64", imm, a] => {
            let i: u32 = imm.parse().unwrap();
            let va = p512(a);
            f512(dispatch_const_u32_256!(i, |C| _mm512_srli_epi64::<C>(va)))
        }
        ["_mm512_ror_epi32", imm, a] => {
            let i: i32 = imm.parse().unwrap();
            let va = p512(a);
            f512(dispatch_const_256!(i, |C| _mm512_ror_epi32::<C>(va)))
        }
        ["_mm512_ror_epi64", imm, a] => {
            let i: i32 = imm.parse().unwrap();
            let va = p512(a);
            f512(dispatch_const_256!(i, |C| _mm512_ror_epi64::<C>(va)))
        }
        ["_mm512_rol_epi64", imm, a] => {
            let i: i32 = imm.parse().unwrap();
            let va = p512(a);
            f512(dispatch_const_256!(i, |C| _mm512_rol_epi64::<C>(va)))
        }
        ["_mm512_rolv_epi64", a, cnt] => f512(_mm512_rolv_epi64(p512(a), p512(cnt))),
        ["_mm512_ternarylogic_epi32", imm, a, b, c] => {
            let i: i32 = imm.parse().unwrap();
            let (va, vb, vc) = (p512(a), p512(b), p512(c));
            f512(dispatch_const_256!(i, |C| _mm512_ternarylogic_epi32::<C>(va, vb, vc)))
        }
        ["_mm512_ternarylogic_epi64", imm, a, b, c] => {
            let i: i32 = imm.parse().unwrap();
            let (va, vb, vc) = (p512(a), p512(b), p512(c));
            f512(dispatch_const_256!(i, |C| _mm512_ternarylogic_epi64::<C>(va, vb, vc)))
        }
        ["_mm512_shuffle_epi8", a, b] => f512(_mm512_shuffle_epi8(p512(a), p512(b))),
        ["_mm512_permutexvar_epi64", idx, a] => f512(_mm512_permutexvar_epi64(p512(idx), p512(a))),
        ["_mm512_permutex2var_epi32", a, idx, b] => f512(_mm512_permutex2var_epi32(p512(a), p512(idx), p512(b))),
        ["_mm512_unpacklo_epi32", a, b] => f512(_mm512_unpacklo_epi32(p512(a), p512(b))),
        ["_mm512_unpackhi_epi32", a, b] => f512(_mm512_unpackhi_epi32(p512(a), p512(b))),
        ["_mm512_unpacklo_epi64", a, b] => f512(_mm512_unpacklo_epi64(p512(a), p512(b))),
        ["_mm512_unpackhi_epi64", a, b] => f512(_mm512_unpackhi_epi64(p512(a), p512(b))),
        ["_mm512_cmpeq_epi32_mask", a, b] => f16(_mm512_cmpeq_epi32_mask(p512(a), p512(b))),
        ["_mm512_cmpge_epi32_mask", a, b] => f16(_mm512_cmpge_epi32_mask(p512(a), p512(b))),
        ["_mm512_cmplt_epu32_mask", a, b] => f16(_mm512_cmplt_epu32_mask(p512(a), p512(b))),
        ["_mm512_mask_add_epi32", src, k, a, b] => f512(_mm512_mask_add_epi32(p512(src), p16(k), p512(a), p512(b))),
        ["_mm512_mask_sub_epi32", src, k, a, b] => f512(_mm512_mask_sub_epi32(p512(src), p16(k), p512(a), p512(b))),
        ["_mm512_mask_mov_epi32", src, k, a] => f512(_mm512_mask_mov_epi32(p512(src), p16(k), p512(a))),
        ["_mm512_mask_xor_epi64", src, k, a, b] => f512(_mm512_mask_xor_epi64(p512(src), p8(k), p512(a), p512(b))),
        ["_mm512_mask_blend_epi64", k, a, b] => f512(_mm512_mask_blend_epi64(p8(k), p512(a), p512(b))),
        // AVX2 / AVX-512 Memory Loads, Stores & Gathers (9)
        ["_mm512_loadu_si512", buf, off] => {
            let b = parse_bytes(buf);
            let o: usize = off.parse().unwrap();
            f512(_mm512_loadu_si512(b.as_ptr().add(o).cast()))
        }
        ["_mm512_maskz_loadu_epi32", k, buf, off] => {
            let b = parse_bytes(buf);
            let o: usize = off.parse().unwrap();
            f512(_mm512_maskz_loadu_epi32(p16(k), b.as_ptr().add(o).cast()))
        }
        ["_mm512_maskz_loadu_epi64", k, buf, off] => {
            let b = parse_bytes(buf);
            let o: usize = off.parse().unwrap();
            f512(_mm512_maskz_loadu_epi64(p8(k), b.as_ptr().add(o).cast()))
        }
        ["_mm512_mask_storeu_epi64", k, buf, off, v] => {
            let mut b = parse_bytes(buf);
            let o: usize = off.parse().unwrap();
            _mm512_mask_storeu_epi64(b.as_mut_ptr().add(o).cast(), p8(k), p512(v));
            format_hex(&b)
        }
        ["_mm256_i32gather_epi32", scale, buf, base, vindex] => {
            let s: i32 = scale.parse().unwrap();
            let b = parse_bytes(buf);
            let o: usize = base.parse().unwrap();
            let ptr = b.as_ptr().add(o).cast::<i32>();
            let idx = p256(vindex);
            f256(match s {
                1 => _mm256_i32gather_epi32::<1>(ptr, idx),
                2 => _mm256_i32gather_epi32::<2>(ptr, idx),
                4 => _mm256_i32gather_epi32::<4>(ptr, idx),
                8 => _mm256_i32gather_epi32::<8>(ptr, idx),
                _ => panic!("bad scale {}", s),
            })
        }
        ["_mm512_i32gather_epi32", scale, vindex, buf, base] => {
            let s: i32 = scale.parse().unwrap();
            let b = parse_bytes(buf);
            let o: usize = base.parse().unwrap();
            let ptr = b.as_ptr().add(o).cast::<i32>();
            let idx = p512(vindex);
            f512(match s {
                1 => _mm512_i32gather_epi32::<1>(idx, ptr),
                2 => _mm512_i32gather_epi32::<2>(idx, ptr),
                4 => _mm512_i32gather_epi32::<4>(idx, ptr),
                8 => _mm512_i32gather_epi32::<8>(idx, ptr),
                _ => panic!("bad scale {}", s),
            })
        }
        ["_mm512_i32gather_epi64", scale, vindex, buf, base] => {
            let s: i32 = scale.parse().unwrap();
            let b = parse_bytes(buf);
            let o: usize = base.parse().unwrap();
            let ptr = b.as_ptr().add(o).cast::<i64>();
            let idx = p256(vindex);
            f512(match s {
                1 => _mm512_i32gather_epi64::<1>(idx, ptr),
                2 => _mm512_i32gather_epi64::<2>(idx, ptr),
                4 => _mm512_i32gather_epi64::<4>(idx, ptr),
                8 => _mm512_i32gather_epi64::<8>(idx, ptr),
                _ => panic!("bad scale {}", s),
            })
        }
        ["_mm512_mask_i32gather_epi32", scale, src, k, vindex, buf, base] => {
            let s: i32 = scale.parse().unwrap();
            let b = parse_bytes(buf);
            let o: usize = base.parse().unwrap();
            let ptr = b.as_ptr().add(o).cast::<i32>();
            let (vsrc, vk, idx) = (p512(src), p16(k), p512(vindex));
            f512(match s {
                1 => _mm512_mask_i32gather_epi32::<1>(vsrc, vk, idx, ptr),
                2 => _mm512_mask_i32gather_epi32::<2>(vsrc, vk, idx, ptr),
                4 => _mm512_mask_i32gather_epi32::<4>(vsrc, vk, idx, ptr),
                8 => _mm512_mask_i32gather_epi32::<8>(vsrc, vk, idx, ptr),
                _ => panic!("bad scale {}", s),
            })
        }
        ["_mm512_mask_i32gather_epi64", scale, src, k, vindex, buf, base] => {
            let s: i32 = scale.parse().unwrap();
            let b = parse_bytes(buf);
            let o: usize = base.parse().unwrap();
            let ptr = b.as_ptr().add(o).cast::<i64>();
            let (vsrc, vk, idx) = (p512(src), p8(k), p256(vindex));
            f512(match s {
                1 => _mm512_mask_i32gather_epi64::<1>(vsrc, vk, idx, ptr),
                2 => _mm512_mask_i32gather_epi64::<2>(vsrc, vk, idx, ptr),
                4 => _mm512_mask_i32gather_epi64::<4>(vsrc, vk, idx, ptr),
                8 => _mm512_mask_i32gather_epi64::<8>(vsrc, vk, idx, ptr),
                _ => panic!("bad scale {}", s),
            })
        }
        other => panic!("unknown x86 op: {:?}", other),
    }
}

fn main() {
    #[cfg(not(target_arch = "x86_64"))]
    panic!("arch-cosim-x86 must be built for x86_64");

    #[cfg(target_arch = "x86_64")]
    {
        assert!(is_x86_feature_detected!("avx512f"), "CPU lacks avx512f");
        assert!(is_x86_feature_detected!("avx512bw"), "CPU lacks avx512bw");
        assert!(is_x86_feature_detected!("avx512vl"), "CPU lacks avx512vl");
        assert!(is_x86_feature_detected!("avx2"), "CPU lacks avx2");
        assert!(is_x86_feature_detected!("sha"), "CPU lacks sha");
        let stdin = io::stdin();
        let stdout = io::stdout();
        let mut out = BufWriter::new(stdout.lock());
        for line in stdin.lock().lines() {
            let line = line.unwrap();
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            let parts: Vec<&str> = trimmed.split_whitespace().collect();
            let res = unsafe { eval_x86(&parts) };
            writeln!(out, "{}", res).unwrap();
        }
        out.flush().unwrap();
    }
}
