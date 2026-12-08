//! Expand schedules for consecutive message blocks in parallel, then run
//! the dependent SHA-512 rounds in their original stream order.
cpufeatures::new!(available, "avx512f", "avx512bw", "bmi2");

macro_rules! rounds {
    ($step:ident) => {{
        macro_rules! eight {
            ($i:expr) => {
                $step!($i);
                $step!($i + 1);
                $step!($i + 2);
                $step!($i + 3);
                $step!($i + 4);
                $step!($i + 5);
                $step!($i + 6);
                $step!($i + 7);
            };
        }
        eight!(0);
        eight!(8);
        eight!(16);
        eight!(24);
        eight!(32);
        eight!(40);
        eight!(48);
        eight!(56);
        eight!(64);
        eight!(72);
    }};
}

#[inline(always)]
fn round(v: [u64; 8], wk: u64) -> [u64; 8] {
    let [a, b, c, d, e, f, g, h] = v;
    let t1 = h
        .wrapping_add(e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41))
        .wrapping_add(g ^ (e & (f ^ g)))
        .wrapping_add(wk);
    let t2 = (a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39))
        .wrapping_add((a & b) ^ (c & (a ^ b)));
    [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g]
}

cpufeatures::new!(dedicated, "sha");
pub(crate) fn prefix<'a>(state: &mut [u64; 8], blocks: &'a [[u8; 128]]) -> &'a [[u8; 128]] {
    if FORCE_SOFT || blocks.len() < 8 || !available::get() {
        return blocks;
    }
    let (groups, tail) = blocks.as_chunks::<8>();
    // SAFETY: available() checks the vector and scalar instruction sets.
    unsafe {
        prescheduled(state, groups);
    }
    tail
}
#[inline]
#[target_feature(enable = "avx512f,avx512bw,bmi2")]
fn schedule_word(w: &mut [core::arch::x86_64::__m512i; 16], i: usize) -> [u64; 8] {
    use core::arch::x86_64::*;
    if i >= 16 {
        let x = w[(i + 1) % 16];
        let y = w[(i + 14) % 16];
        let a = _mm512_ternarylogic_epi64::<0x96>(
            _mm512_ror_epi64::<1>(x),
            _mm512_ror_epi64::<8>(x),
            _mm512_srli_epi64::<7>(x),
        );
        let b = _mm512_ternarylogic_epi64::<0x96>(
            _mm512_ror_epi64::<19>(y),
            _mm512_ror_epi64::<61>(y),
            _mm512_srli_epi64::<6>(y),
        );
        w[i % 16] = _mm512_add_epi64(
            _mm512_add_epi64(a, b),
            _mm512_add_epi64(w[i % 16], w[(i + 9) % 16]),
        );
    }
    let wk = _mm512_add_epi64(w[i % 16], _mm512_set1_epi64(super::K[i] as i64));
    let q0 = _mm512_extracti32x4_epi32::<0>(wk);
    let q1 = _mm512_extracti32x4_epi32::<1>(wk);
    let q2 = _mm512_extracti32x4_epi32::<2>(wk);
    let q3 = _mm512_extracti32x4_epi32::<3>(wk);
    [
        _mm_extract_epi64::<0>(q0) as u64,
        _mm_extract_epi64::<1>(q0) as u64,
        _mm_extract_epi64::<0>(q1) as u64,
        _mm_extract_epi64::<1>(q1) as u64,
        _mm_extract_epi64::<0>(q2) as u64,
        _mm_extract_epi64::<1>(q2) as u64,
        _mm_extract_epi64::<0>(q3) as u64,
        _mm_extract_epi64::<1>(q3) as u64,
    ]
}

#[inline]
#[target_feature(enable = "avx512f,avx512bw,bmi2")]
fn schedule_table(mut w: [core::arch::x86_64::__m512i; 16]) -> [[u64; 8]; 80] {
    let mut ordered = [[0u64; 8]; 80];
    // Expand in round order with fixed ring-buffer indices. Dynamic indices
    // spill the sixteen-word sliding window on some AVX-512 processors.
    macro_rules! expand {
        ($index:expr) => {{
            let i: usize = $index;
            ordered[i] = schedule_word(&mut w, i);
        }};
    }
    rounds!(expand);
    ordered
}

#[target_feature(enable = "avx512f,avx512bw,bmi2")]
fn prescheduled(state: &mut [u64; 8], groups: &[[[u8; 128]; 8]]) {
    use core::arch::x86_64::*;
    for blocks in groups {
        let w: [__m512i; 16] = core::array::from_fn(|i| {
            let word = |lane: usize| {
                let b = &blocks[lane][8 * i..8 * i + 8];
                u64::from_be_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]) as i64
            };
            _mm512_setr_epi64(
                word(0),
                word(1),
                word(2),
                word(3),
                word(4),
                word(5),
                word(6),
                word(7),
            )
        });
        let ordered = schedule_table(w);
        for lane in 0..8 {
            let mut v = *state;
            macro_rules! step {
                ($i:expr) => {{
                    v = round(v, ordered[$i][lane]);
                }};
            }
            rounds!(step);
            for i in 0..8 {
                state[i] = state[i].wrapping_add(v[i]);
            }
        }
    }
}

cpufeatures::new!(has_bmi2, "bmi2");
cpufeatures::new!(hardware_backend, "avx2");
// RustCrypto also honors these build-time overrides before runtime detection.
#[allow(unexpected_cfgs)]
const FORCE_SOFT: bool = cfg!(any(sha2_backend = "soft", sha2_512_backend = "soft"));

pub(crate) fn remainder(state: &mut [u64; 8], blocks: &[[u8; 128]]) {
    if FORCE_SOFT {
        scalar(state, blocks);
    } else if has_bmi2::get() && !dedicated::get() {
        // SAFETY: the checked feature enables the BMI2-specialized code generation.
        unsafe { scalar_bmi2(state, blocks) };
    } else if hardware_backend::get() {
        sha2_platform::block_api::compress512(state, blocks);
    } else {
        scalar(state, blocks);
    }
}

#[target_feature(enable = "bmi2")]
fn scalar_bmi2(state: &mut [u64; 8], blocks: &[[u8; 128]]) {
    scalar(state, blocks);
}

#[inline(always)]
fn scalar(state: &mut [u64; 8], blocks: &[[u8; 128]]) {
    for block in blocks {
        let mut w = core::array::from_fn(|i| read_word(block, i));
        let mut v = *state;
        macro_rules! step {
            ($i:expr) => {
                v = scalar_step::<{ $i }>(v, &mut w)
            };
        }
        rounds!(step);
        for i in 0..8 {
            state[i] = state[i].wrapping_add(v[i]);
        }
    }
}

#[inline(always)]
fn read_word(block: &[u8; 128], i: usize) -> u64 {
    u64::from_be_bytes(block[i * 8..(i + 1) * 8].try_into().unwrap())
}

#[inline(always)]
fn scalar_step<const I: usize>(v: [u64; 8], w: &mut [u64; 16]) -> [u64; 8] {
    if I >= 16 {
        let x = w[(I + 1) % 16];
        let y = w[(I + 14) % 16];
        w[I % 16] = w[I % 16]
            .wrapping_add(w[(I + 9) % 16])
            .wrapping_add(x.rotate_right(1) ^ x.rotate_right(8) ^ (x >> 7))
            .wrapping_add(y.rotate_right(19) ^ y.rotate_right(61) ^ (y >> 6));
    }
    round(v, w[I % 16].wrapping_add(super::K[I]))
}
