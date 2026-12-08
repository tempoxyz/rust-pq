//! Eight independent SHA-512 compressions across the 64-bit AVX-512 lanes.
use core::arch::x86_64::*;

#[inline]
#[target_feature(enable = "avx512f")]
fn store_u64x8(v: __m512i) -> [u64; 8] {
    let q0 = _mm512_extracti32x4_epi32::<0>(v);
    let q1 = _mm512_extracti32x4_epi32::<1>(v);
    let q2 = _mm512_extracti32x4_epi32::<2>(v);
    let q3 = _mm512_extracti32x4_epi32::<3>(v);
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
#[target_feature(enable = "avx512f,avx512bw")]
pub(super) fn compress_parents<const N: usize>(
    state: &[u64; 8],
    blocks: &[[u8; 128]; 8],
    output: &mut [[u8; N]],
) {
    let initial = state.map(|x| _mm512_set1_epi64(x as i64));
    let w: [__m512i; 16] = core::array::from_fn(|i| {
        let word = |l: usize| {
            let b = &blocks[l][8 * i..8 * i + 8];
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
    let digest = compress(initial, w);
    for i in 0..N / 8 {
        let lanes = store_u64x8(digest[i]);
        for (lane, x) in lanes.into_iter().enumerate() {
            output[lane][8 * i..8 * i + 8].copy_from_slice(&x.to_be_bytes());
        }
    }
}

#[inline]
#[target_feature(enable = "avx512f")]
fn compression_step<const I: usize>(s: &mut [__m512i; 8], w: &mut [__m512i; 16]) {
    if I >= 16 {
        let x = w[(I + 1) % 16];
        let y = w[(I + 14) % 16];
        let s0 = _mm512_ternarylogic_epi64::<0x96>(
            _mm512_ror_epi64::<1>(x),
            _mm512_ror_epi64::<8>(x),
            _mm512_srli_epi64::<7>(x),
        );
        let s1 = _mm512_ternarylogic_epi64::<0x96>(
            _mm512_ror_epi64::<19>(y),
            _mm512_ror_epi64::<61>(y),
            _mm512_srli_epi64::<6>(y),
        );
        w[I % 16] = _mm512_add_epi64(
            _mm512_add_epi64(w[I % 16], w[(I + 9) % 16]),
            _mm512_add_epi64(s0, s1),
        );
    }
    let [a, b, c, d, e, f, g, h] = *s;
    let sum1 = _mm512_ternarylogic_epi64::<0x96>(
        _mm512_ror_epi64::<14>(e),
        _mm512_ror_epi64::<18>(e),
        _mm512_ror_epi64::<41>(e),
    );
    let ch = _mm512_ternarylogic_epi64::<0xca>(e, f, g);
    let wk = _mm512_add_epi64(w[I % 16], _mm512_set1_epi64(super::K[I] as i64));
    let t1 = _mm512_add_epi64(_mm512_add_epi64(h, sum1), _mm512_add_epi64(ch, wk));
    let sum0 = _mm512_ternarylogic_epi64::<0x96>(
        _mm512_ror_epi64::<28>(a),
        _mm512_ror_epi64::<34>(a),
        _mm512_ror_epi64::<39>(a),
    );
    let maj = _mm512_ternarylogic_epi64::<0xe8>(a, b, c);
    *s = [
        _mm512_add_epi64(t1, _mm512_add_epi64(sum0, maj)),
        a,
        b,
        c,
        _mm512_add_epi64(d, t1),
        e,
        f,
        g,
    ];
}

#[target_feature(enable = "avx512f")]
fn compress(initial: [__m512i; 8], mut w: [__m512i; 16]) -> [__m512i; 8] {
    let mut s = initial;
    macro_rules! step {
        ($i:expr) => {{
            const I: usize = $i;
            compression_step::<I>(&mut s, &mut w);
        }};
    }
    macro_rules! four {
        ($i:expr) => {
            step!($i);
            step!($i + 1);
            step!($i + 2);
            step!($i + 3);
        };
    }
    four!(0);
    four!(4);
    four!(8);
    four!(12);
    four!(16);
    four!(20);
    four!(24);
    four!(28);
    four!(32);
    four!(36);
    four!(40);
    four!(44);
    four!(48);
    four!(52);
    four!(56);
    four!(60);
    four!(64);
    four!(68);
    four!(72);
    four!(76);
    macro_rules! add {
        ($i:expr) => {
            _mm512_add_epi64(initial[$i], s[$i])
        };
    }
    [
        add!(0),
        add!(1),
        add!(2),
        add!(3),
        add!(4),
        add!(5),
        add!(6),
        add!(7),
    ]
}

pub(crate) fn key_digests<const N: usize, const L: usize>(
    state: &[u64; 8],
    inputs: &[[u8; L]],
    out: &mut [[u8; N]],
) {
    assert!(
        crate::sha256::x86::avx512_available()
            && matches!((N, L), (24, 1280) | (32, 2304))
            && inputs.len() == out.len()
            && !inputs.is_empty()
            && inputs.len() <= 8
    );
    // SAFETY: feature detection, slice dimensions and complete blocks checked above.
    unsafe { digest_groups(state, inputs, out) };
}
#[target_feature(enable = "avx512f,avx512bw")]
fn digest_groups<const N: usize, const L: usize>(
    seed: &[u64; 8],
    inputs: &[[u8; L]],
    out: &mut [[u8; N]],
) {
    let mut state = seed.map(|x| _mm512_set1_epi64(x as i64));
    for off in (0..L).step_by(128) {
        let words = core::array::from_fn(|i| {
            let mut lanes = [0i64; 8];
            for (lane, block) in inputs.iter().enumerate() {
                let b = &block[off + 8 * i..off + 8 * i + 8];
                lanes[lane] =
                    u64::from_be_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]) as i64;
            }
            _mm512_setr_epi64(
                lanes[0], lanes[1], lanes[2], lanes[3], lanes[4], lanes[5], lanes[6], lanes[7],
            )
        });
        state = compress(state, words);
    }
    for i in 0..N / 8 {
        let words = store_u64x8(state[i]);
        for lane in 0..out.len() {
            out[lane][8 * i..8 * i + 8].copy_from_slice(&words[lane].to_be_bytes());
        }
    }
}
