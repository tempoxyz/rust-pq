#![allow(clippy::all)]
#[cfg(target_arch = "aarch64")]
use core::arch::aarch64::*;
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

#[repr(align(16))]
struct AlignedBuf([u8; 256]);

fn format_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0xf) as usize] as char);
    }
    s
}

#[cfg(target_arch = "aarch64")]
fn p8(s: &str) -> u8 { parse_hex::<1>(s)[0] }
#[cfg(target_arch = "aarch64")]
fn p16(s: &str) -> u16 { u16::from_le_bytes(parse_hex::<2>(s)) }
#[cfg(target_arch = "aarch64")]
fn p32(s: &str) -> u32 { u32::from_le_bytes(parse_hex::<4>(s)) }
#[cfg(target_arch = "aarch64")]
fn p64(s: &str) -> u64 { u64::from_le_bytes(parse_hex::<8>(s)) }
#[cfg(target_arch = "aarch64")]
fn pu8x8(s: &str) -> uint8x8_t { unsafe { transmute(parse_hex::<8>(s)) } }
#[cfg(target_arch = "aarch64")]
fn pu64x1(s: &str) -> uint64x1_t { unsafe { transmute(parse_hex::<8>(s)) } }
#[cfg(target_arch = "aarch64")]
fn pu8x16(s: &str) -> uint8x16_t { unsafe { transmute(parse_hex::<16>(s)) } }
#[cfg(target_arch = "aarch64")]
fn pu16x8(s: &str) -> uint16x8_t { unsafe { transmute(parse_hex::<16>(s)) } }
#[cfg(target_arch = "aarch64")]
fn pu32x4(s: &str) -> uint32x4_t { unsafe { transmute(parse_hex::<16>(s)) } }
#[cfg(target_arch = "aarch64")]
fn pu64x2(s: &str) -> uint64x2_t { unsafe { transmute(parse_hex::<16>(s)) } }

#[cfg(target_arch = "aarch64")]
fn f64_u64(v: u64) -> String { format_hex(&v.to_le_bytes()) }
#[cfg(target_arch = "aarch64")]
fn f64_v<T>(v: T) -> String {
    assert_eq!(core::mem::size_of::<T>(), 8);
    let b: [u8; 8] = unsafe { core::mem::transmute_copy(&v) };
    format_hex(&b)
}
#[cfg(target_arch = "aarch64")]
fn f128_v<T>(v: T) -> String {
    assert_eq!(core::mem::size_of::<T>(), 16);
    let b: [u8; 16] = unsafe { core::mem::transmute_copy(&v) };
    format_hex(&b)
}

macro_rules! dispatch_const_0_63 {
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
        match $imm {
            0..=15 => arm16!(0),
            16..=31 => arm16!(16),
            32..=47 => arm16!(32),
            48..=63 => arm16!(48),
            _ => panic!("imm out of 0..63: {}", $imm),
        }
    }};
}

macro_rules! dispatch_const_1_64 {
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
        match $imm {
            1..=16 => arm16!(1),
            17..=32 => arm16!(17),
            33..=48 => arm16!(33),
            49..=64 => arm16!(49),
            _ => panic!("imm out of 1..64: {}", $imm),
        }
    }};
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon,sha2,sha3")]
unsafe fn eval_arm(parts: &[&str]) -> String {
    match parts {
        // NEON (34)
        ["vaddq_u32", a, b] => f128_v(vaddq_u32(pu32x4(a), pu32x4(b))),
        ["vaddq_u64", a, b] => f128_v(vaddq_u64(pu64x2(a), pu64x2(b))),
        ["vandq_u32", a, b] => f128_v(vandq_u32(pu32x4(a), pu32x4(b))),
        ["vorrq_u32", a, b] => f128_v(vorrq_u32(pu32x4(a), pu32x4(b))),
        ["veorq_u64", a, b] => f128_v(veorq_u64(pu64x2(a), pu64x2(b))),
        ["vbicq_u64", a, b] => f128_v(vbicq_u64(pu64x2(a), pu64x2(b))),
        ["vcreate_u64", a] => f64_v(vcreate_u64(p64(a))),
        ["vdup_n_u8", a] => f64_v(vdup_n_u8(p8(a))),
        ["vdup_n_u64", a] => f64_v(vdup_n_u64(p64(a))),
        ["vdupq_n_u32", a] => f128_v(vdupq_n_u32(p32(a))),
        ["vdupq_n_u64", a] => f128_v(vdupq_n_u64(p64(a))),
        ["vcombine_u8", lo, hi] => f128_v(vcombine_u8(pu8x8(lo), pu8x8(hi))),
        ["vcombine_u64", lo, hi] => f128_v(vcombine_u64(pu64x1(lo), pu64x1(hi))),
        ["vget_low_u8", a] => f64_v(vget_low_u8(pu8x16(a))),
        ["vgetq_lane_u64", imm, a] => {
            let i: i32 = imm.parse().unwrap();
            let va = pu64x2(a);
            f64_u64(match i {
                0 => vgetq_lane_u64::<0>(va),
                1 => vgetq_lane_u64::<1>(va),
                _ => panic!("bad lane {}", i),
            })
        }
        ["vsetq_lane_u16", imm, val, a] => {
            let i: i32 = imm.parse().unwrap();
            let (v, va) = (p16(val), pu16x8(a));
            f128_v(match i {
                0 => vsetq_lane_u16::<0>(v, va),
                1 => vsetq_lane_u16::<1>(v, va),
                2 => vsetq_lane_u16::<2>(v, va),
                3 => vsetq_lane_u16::<3>(v, va),
                4 => vsetq_lane_u16::<4>(v, va),
                5 => vsetq_lane_u16::<5>(v, va),
                6 => vsetq_lane_u16::<6>(v, va),
                7 => vsetq_lane_u16::<7>(v, va),
                _ => panic!("bad lane {}", i),
            })
        }
        ["vsetq_lane_u32", imm, val, a] => {
            let i: i32 = imm.parse().unwrap();
            let (v, va) = (p32(val), pu32x4(a));
            f128_v(match i {
                0 => vsetq_lane_u32::<0>(v, va),
                1 => vsetq_lane_u32::<1>(v, va),
                2 => vsetq_lane_u32::<2>(v, va),
                3 => vsetq_lane_u32::<3>(v, va),
                _ => panic!("bad lane {}", i),
            })
        }
        ["vextq_u16", imm, a, b] => {
            let i: i32 = imm.parse().unwrap();
            let (va, vb) = (pu16x8(a), pu16x8(b));
            f128_v(match i {
                0 => vextq_u16::<0>(va, vb),
                1 => vextq_u16::<1>(va, vb),
                2 => vextq_u16::<2>(va, vb),
                3 => vextq_u16::<3>(va, vb),
                4 => vextq_u16::<4>(va, vb),
                5 => vextq_u16::<5>(va, vb),
                6 => vextq_u16::<6>(va, vb),
                7 => vextq_u16::<7>(va, vb),
                _ => panic!("bad ext16 {}", i),
            })
        }
        ["vextq_u32", imm, a, b] => {
            let i: i32 = imm.parse().unwrap();
            let (va, vb) = (pu32x4(a), pu32x4(b));
            f128_v(match i {
                0 => vextq_u32::<0>(va, vb),
                1 => vextq_u32::<1>(va, vb),
                2 => vextq_u32::<2>(va, vb),
                3 => vextq_u32::<3>(va, vb),
                _ => panic!("bad ext32 {}", i),
            })
        }
        ["vextq_u64", imm, a, b] => {
            let i: i32 = imm.parse().unwrap();
            let (va, vb) = (pu64x2(a), pu64x2(b));
            f128_v(match i {
                0 => vextq_u64::<0>(va, vb),
                1 => vextq_u64::<1>(va, vb),
                _ => panic!("bad ext64 {}", i),
            })
        }
        ["vrev32q_u8", a] => f128_v(vrev32q_u8(pu8x16(a))),
        ["vrev32q_u16", a] => f128_v(vrev32q_u16(pu16x8(a))),
        ["vrev64q_u8", a] => f128_v(vrev64q_u8(pu8x16(a))),
        ["vshlq_n_u32", n, a] => {
            let i: i32 = n.parse().unwrap();
            let va = pu32x4(a);
            assert!((0..=31).contains(&i));
            f128_v(match i {
                0 => vshlq_n_u32::<0>(va), 1 => vshlq_n_u32::<1>(va), 2 => vshlq_n_u32::<2>(va), 3 => vshlq_n_u32::<3>(va),
                4 => vshlq_n_u32::<4>(va), 5 => vshlq_n_u32::<5>(va), 6 => vshlq_n_u32::<6>(va), 7 => vshlq_n_u32::<7>(va),
                8 => vshlq_n_u32::<8>(va), 9 => vshlq_n_u32::<9>(va), 10 => vshlq_n_u32::<10>(va), 11 => vshlq_n_u32::<11>(va),
                12 => vshlq_n_u32::<12>(va), 13 => vshlq_n_u32::<13>(va), 14 => vshlq_n_u32::<14>(va), 15 => vshlq_n_u32::<15>(va),
                16 => vshlq_n_u32::<16>(va), 17 => vshlq_n_u32::<17>(va), 18 => vshlq_n_u32::<18>(va), 19 => vshlq_n_u32::<19>(va),
                20 => vshlq_n_u32::<20>(va), 21 => vshlq_n_u32::<21>(va), 22 => vshlq_n_u32::<22>(va), 23 => vshlq_n_u32::<23>(va),
                24 => vshlq_n_u32::<24>(va), 25 => vshlq_n_u32::<25>(va), 26 => vshlq_n_u32::<26>(va), 27 => vshlq_n_u32::<27>(va),
                28 => vshlq_n_u32::<28>(va), 29 => vshlq_n_u32::<29>(va), 30 => vshlq_n_u32::<30>(va), _ => vshlq_n_u32::<31>(va),
            })
        }
        ["vshrq_n_u32", n, a] => {
            let i: i32 = n.parse().unwrap();
            let va = pu32x4(a);
            assert!((1..=32).contains(&i));
            f128_v(match i {
                1 => vshrq_n_u32::<1>(va), 2 => vshrq_n_u32::<2>(va), 3 => vshrq_n_u32::<3>(va), 4 => vshrq_n_u32::<4>(va),
                5 => vshrq_n_u32::<5>(va), 6 => vshrq_n_u32::<6>(va), 7 => vshrq_n_u32::<7>(va), 8 => vshrq_n_u32::<8>(va),
                9 => vshrq_n_u32::<9>(va), 10 => vshrq_n_u32::<10>(va), 11 => vshrq_n_u32::<11>(va), 12 => vshrq_n_u32::<12>(va),
                13 => vshrq_n_u32::<13>(va), 14 => vshrq_n_u32::<14>(va), 15 => vshrq_n_u32::<15>(va), 16 => vshrq_n_u32::<16>(va),
                17 => vshrq_n_u32::<17>(va), 18 => vshrq_n_u32::<18>(va), 19 => vshrq_n_u32::<19>(va), 20 => vshrq_n_u32::<20>(va),
                21 => vshrq_n_u32::<21>(va), 22 => vshrq_n_u32::<22>(va), 23 => vshrq_n_u32::<23>(va), 24 => vshrq_n_u32::<24>(va),
                25 => vshrq_n_u32::<25>(va), 26 => vshrq_n_u32::<26>(va), 27 => vshrq_n_u32::<27>(va), 28 => vshrq_n_u32::<28>(va),
                29 => vshrq_n_u32::<29>(va), 30 => vshrq_n_u32::<30>(va), 31 => vshrq_n_u32::<31>(va), _ => vshrq_n_u32::<32>(va),
            })
        }
        ["vshlq_n_u64", n, a] => {
            let i: i32 = n.parse().unwrap();
            let va = pu64x2(a);
            f128_v(dispatch_const_0_63!(i, |C| vshlq_n_u64::<C>(va)))
        }
        ["vsriq_n_u64", n, a, b] => {
            let i: i32 = n.parse().unwrap();
            let (va, vb) = (pu64x2(a), pu64x2(b));
            f128_v(dispatch_const_1_64!(i, |C| vsriq_n_u64::<C>(va, vb)))
        }
        ["vreinterpretq_u16_u32", a] => f128_v(vreinterpretq_u16_u32(pu32x4(a))),
        ["vreinterpretq_u16_u64", a] => f128_v(vreinterpretq_u16_u64(pu64x2(a))),
        ["vreinterpretq_u32_u16", a] => f128_v(vreinterpretq_u32_u16(pu16x8(a))),
        ["vreinterpretq_u32_u8", a]  => f128_v(vreinterpretq_u32_u8(pu8x16(a))),
        ["vreinterpretq_u64_u8", a]  => f128_v(vreinterpretq_u64_u8(pu8x16(a))),
        ["vreinterpretq_u8_u32", a]  => f128_v(vreinterpretq_u8_u32(pu32x4(a))),
        ["vreinterpretq_u8_u64", a]  => f128_v(vreinterpretq_u8_u64(pu64x2(a))),
        // SHA-2 (8)
        ["vsha256hq_u32", a, b, c]   => f128_v(vsha256hq_u32(pu32x4(a), pu32x4(b), pu32x4(c))),
        ["vsha256h2q_u32", a, b, c]  => f128_v(vsha256h2q_u32(pu32x4(a), pu32x4(b), pu32x4(c))),
        ["vsha256su0q_u32", a, b]    => f128_v(vsha256su0q_u32(pu32x4(a), pu32x4(b))),
        ["vsha256su1q_u32", a, b, c] => f128_v(vsha256su1q_u32(pu32x4(a), pu32x4(b), pu32x4(c))),
        ["vsha512hq_u64", a, b, c]   => f128_v(vsha512hq_u64(pu64x2(a), pu64x2(b), pu64x2(c))),
        ["vsha512h2q_u64", a, b, c]  => f128_v(vsha512h2q_u64(pu64x2(a), pu64x2(b), pu64x2(c))),
        ["vsha512su0q_u64", a, b]    => f128_v(vsha512su0q_u64(pu64x2(a), pu64x2(b))),
        ["vsha512su1q_u64", a, b, c] => f128_v(vsha512su1q_u64(pu64x2(a), pu64x2(b), pu64x2(c))),
        // SHA-3 (4)
        ["veor3q_u64", a, b, c]  => f128_v(veor3q_u64(pu64x2(a), pu64x2(b), pu64x2(c))),
        ["vbcaxq_u64", a, b, c]  => f128_v(vbcaxq_u64(pu64x2(a), pu64x2(b), pu64x2(c))),
        ["vrax1q_u64", a, b]     => f128_v(vrax1q_u64(pu64x2(a), pu64x2(b))),
        ["vxarq_u64", imm, a, b] => {
            let i: i32 = imm.parse().unwrap();
            let (va, vb) = (pu64x2(a), pu64x2(b));
            f128_v(dispatch_const_0_63!(i, |C| vxarq_u64::<C>(va, vb)))
        }
        // NEON Memory Loads & Stores (8)
        ["vld1_u8", buf, off] => {
            let b = parse_bytes(buf);
            let o: usize = off.parse().unwrap();
            f64_v(vld1_u8(b.as_ptr().add(o)))
        }
        ["vld1q_u8", buf, off] => {
            let b = parse_bytes(buf);
            let o: usize = off.parse().unwrap();
            f128_v(vld1q_u8(b.as_ptr().add(o)))
        }
        ["vld1q_u32", buf, off] => {
            let b = parse_bytes(buf);
            let o: usize = off.parse().unwrap();
            let mut ab = AlignedBuf([0u8; 256]);
            ab.0[..b.len()].copy_from_slice(&b);
            f128_v(vld1q_u32(ab.0.as_ptr().add(o).cast::<u32>()))
        }
        ["vld1q_u64", buf, off] => {
            let b = parse_bytes(buf);
            let o: usize = off.parse().unwrap();
            let mut ab = AlignedBuf([0u8; 256]);
            ab.0[..b.len()].copy_from_slice(&b);
            f128_v(vld1q_u64(ab.0.as_ptr().add(o).cast::<u64>()))
        }
        ["vst1_u8", buf, off, v] => {
            let mut b = parse_bytes(buf);
            let o: usize = off.parse().unwrap();
            vst1_u8(b.as_mut_ptr().add(o), pu8x8(v));
            format_hex(&b)
        }
        ["vst1q_u8", buf, off, v] => {
            let mut b = parse_bytes(buf);
            let o: usize = off.parse().unwrap();
            vst1q_u8(b.as_mut_ptr().add(o), pu8x16(v));
            format_hex(&b)
        }
        ["vst1q_u32", buf, off, v] => {
            let b = parse_bytes(buf);
            let o: usize = off.parse().unwrap();
            let mut ab = AlignedBuf([0u8; 256]);
            ab.0[..b.len()].copy_from_slice(&b);
            vst1q_u32(ab.0.as_mut_ptr().add(o).cast::<u32>(), pu32x4(v));
            format_hex(&ab.0[..b.len()])
        }
        ["vst1q_u64", buf, off, v] => {
            let b = parse_bytes(buf);
            let o: usize = off.parse().unwrap();
            let mut ab = AlignedBuf([0u8; 256]);
            ab.0[..b.len()].copy_from_slice(&b);
            vst1q_u64(ab.0.as_mut_ptr().add(o).cast::<u64>(), pu64x2(v));
            format_hex(&ab.0[..b.len()])
        }
        other => panic!("unknown arm op: {:?}", other),
    }
}

fn main() {
    #[cfg(not(target_arch = "aarch64"))]
    panic!("arch-cosim-arm must be built for aarch64");

    #[cfg(target_arch = "aarch64")]
    {
        assert!(std::arch::is_aarch64_feature_detected!("neon"), "CPU lacks neon");
        assert!(std::arch::is_aarch64_feature_detected!("sha2"), "CPU lacks sha2");
        assert!(std::arch::is_aarch64_feature_detected!("sha3"), "CPU lacks sha3");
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
            let res = unsafe { eval_arm(&parts) };
            writeln!(out, "{}", res).unwrap();
        }
        out.flush().unwrap();
    }
}
