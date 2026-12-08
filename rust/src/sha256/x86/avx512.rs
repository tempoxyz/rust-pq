//! Sixteen independent SHA-256 chains. Keep message words transposed across
//! steps. Only the counter and the truncated digest change between steps.
use core::arch::x86_64::*;

#[inline]
#[target_feature(enable = "avx512f")]
fn load_i32x16(w: [i32; 16]) -> __m512i {
    _mm512_setr_epi32(
        w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7], w[8], w[9], w[10], w[11], w[12], w[13],
        w[14], w[15],
    )
}

#[inline]
#[target_feature(enable = "avx512f")]
fn compression_step<const I: usize>(state: &mut [__m512i; 8], w: &mut [__m512i; 16]) {
    if I >= 16 {
        let x = w[(I + 1) % 16];
        let y = w[(I + 14) % 16];
        let s0 = _mm512_ternarylogic_epi32::<0x96>(
            _mm512_ror_epi32::<7>(x),
            _mm512_ror_epi32::<18>(x),
            _mm512_srli_epi32::<3>(x),
        );
        let s1 = _mm512_ternarylogic_epi32::<0x96>(
            _mm512_ror_epi32::<17>(y),
            _mm512_ror_epi32::<19>(y),
            _mm512_srli_epi32::<10>(y),
        );
        w[I % 16] = _mm512_add_epi32(
            _mm512_add_epi32(w[I % 16], w[(I + 9) % 16]),
            _mm512_add_epi32(s0, s1),
        );
    }
    *state = round(*state, w[I % 16], super::super::K[I]);
}

// Expand within the chain loop so the compiler can specialize digest truncation.
macro_rules! compression {
    ($initial:expr,$state:expr,$words:expr) => {{
        let initial = $initial;
        let mut state = $state;
        let mut w = $words;

        // Constant indices expose the rolling schedule to register allocation.
        macro_rules! step {
            ($i:expr) => {{
                const I: usize = $i;
                compression_step::<I>(&mut state, &mut w);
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
        macro_rules! add {
            ($i:expr) => {
                _mm512_add_epi32(initial[$i], state[$i])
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
    }};
}

// Two independent 16-lane SHA-256 blocks interleaved round-by-round (32 lanes total).
macro_rules! compression_2x {
    ($initial:expr,$state0:expr,$words0:expr,$state1:expr,$words1:expr) => {{
        let initial = $initial;
        let mut s0 = $state0;
        let mut w0 = $words0;
        let mut s1 = $state1;
        let mut w1 = $words1;

        macro_rules! step2 {
            ($i:expr) => {{
                const I: usize = $i;
                compression_step::<I>(&mut s0, &mut w0);
                compression_step::<I>(&mut s1, &mut w1);
            }};
        }
        macro_rules! four2 {
            ($i:expr) => {
                step2!($i);
                step2!($i + 1);
                step2!($i + 2);
                step2!($i + 3);
            };
        }
        four2!(4);
        four2!(8);
        four2!(12);
        four2!(16);
        four2!(20);
        four2!(24);
        four2!(28);
        four2!(32);
        four2!(36);
        four2!(40);
        four2!(44);
        four2!(48);
        four2!(52);
        four2!(56);
        four2!(60);
        let out0 = [
            _mm512_add_epi32(initial[0], s0[0]),
            _mm512_add_epi32(initial[1], s0[1]),
            _mm512_add_epi32(initial[2], s0[2]),
            _mm512_add_epi32(initial[3], s0[3]),
            _mm512_add_epi32(initial[4], s0[4]),
            _mm512_add_epi32(initial[5], s0[5]),
            _mm512_add_epi32(initial[6], s0[6]),
            _mm512_add_epi32(initial[7], s0[7]),
        ];
        let out1 = [
            _mm512_add_epi32(initial[0], s1[0]),
            _mm512_add_epi32(initial[1], s1[1]),
            _mm512_add_epi32(initial[2], s1[2]),
            _mm512_add_epi32(initial[3], s1[3]),
            _mm512_add_epi32(initial[4], s1[4]),
            _mm512_add_epi32(initial[5], s1[5]),
            _mm512_add_epi32(initial[6], s1[6]),
            _mm512_add_epi32(initial[7], s1[7]),
        ];
        (out0, out1)
    }};
}

// 16-lane SHA-256 starting at round 5 (when w[0..5] are uniform across all lanes).
macro_rules! compression_from5 {
    ($initial:expr,$state:expr,$words:expr) => {{
        let initial = $initial;
        let mut state = $state;
        let mut w = $words;

        macro_rules! step {
            ($i:expr) => {{
                const I: usize = $i;
                compression_step::<I>(&mut state, &mut w);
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
        step!(5);
        step!(6);
        step!(7);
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
        [
            _mm512_add_epi32(initial[0], state[0]),
            _mm512_add_epi32(initial[1], state[1]),
            _mm512_add_epi32(initial[2], state[2]),
            _mm512_add_epi32(initial[3], state[3]),
            _mm512_add_epi32(initial[4], state[4]),
            _mm512_add_epi32(initial[5], state[5]),
            _mm512_add_epi32(initial[6], state[6]),
            _mm512_add_epi32(initial[7], state[7]),
        ]
    }};
}

// 32-lane SHA-256 starting at round 5 (when w[0..5] are uniform across all 32 lanes).
macro_rules! compression_2x_from5 {
    ($initial:expr,$state0:expr,$words0:expr,$state1:expr,$words1:expr) => {{
        let initial = $initial;
        let mut s0 = $state0;
        let mut w0 = $words0;
        let mut s1 = $state1;
        let mut w1 = $words1;

        macro_rules! step2 {
            ($i:expr) => {{
                const I: usize = $i;
                compression_step::<I>(&mut s0, &mut w0);
                compression_step::<I>(&mut s1, &mut w1);
            }};
        }
        macro_rules! four2 {
            ($i:expr) => {
                step2!($i);
                step2!($i + 1);
                step2!($i + 2);
                step2!($i + 3);
            };
        }
        step2!(5);
        step2!(6);
        step2!(7);
        four2!(8);
        four2!(12);
        four2!(16);
        four2!(20);
        four2!(24);
        four2!(28);
        four2!(32);
        four2!(36);
        four2!(40);
        four2!(44);
        four2!(48);
        four2!(52);
        four2!(56);
        four2!(60);
        let out0 = [
            _mm512_add_epi32(initial[0], s0[0]),
            _mm512_add_epi32(initial[1], s0[1]),
            _mm512_add_epi32(initial[2], s0[2]),
            _mm512_add_epi32(initial[3], s0[3]),
            _mm512_add_epi32(initial[4], s0[4]),
            _mm512_add_epi32(initial[5], s0[5]),
            _mm512_add_epi32(initial[6], s0[6]),
            _mm512_add_epi32(initial[7], s0[7]),
        ];
        let out1 = [
            _mm512_add_epi32(initial[0], s1[0]),
            _mm512_add_epi32(initial[1], s1[1]),
            _mm512_add_epi32(initial[2], s1[2]),
            _mm512_add_epi32(initial[3], s1[3]),
            _mm512_add_epi32(initial[4], s1[4]),
            _mm512_add_epi32(initial[5], s1[5]),
            _mm512_add_epi32(initial[6], s1[6]),
            _mm512_add_epi32(initial[7], s1[7]),
        ];
        (out0, out1)
    }};
}

#[target_feature(enable = "avx512f,avx512bw")]
pub(super) fn chains<const N: usize>(
    state: &[u32; 8],
    blocks: &mut [[u8; 64]],
    start: &[u32],
    end: &[u32],
) {
    debug_assert!(matches!(N, 16 | 24 | 32));
    let initial = state.map(|v| _mm512_set1_epi32(v as i32));
    let stride = _mm512_set_epi32(
        240, 224, 208, 192, 176, 160, 144, 128, 112, 96, 80, 64, 48, 32, 16, 0,
    );
    let swap = _mm512_broadcast_i32x4(_mm_set_epi32(
        0x0c0d0e0f, 0x08090a0b, 0x04050607, 0x00010203,
    ));
    for offset in (0..blocks.len()).step_by(16) {
        let len = (blocks.len() - offset).min(16);
        let batch = &mut blocks[offset..offset + len];
        // A short last batch has too few useful lanes on SHA-NI machines.
        if batch.len() < 8 && super::sha_ni::get() {
            // SAFETY: SHA-NI, SSSE3 and SSE4.1 are present.
            unsafe { super::chains::<N>(state, batch, &start[offset..], &end[offset..]) };
            continue;
        }
        let mask = (u16::MAX >> (16 - batch.len())) as __mmask16;
        let mut start_arr = [0i32; 16];
        let mut end_arr = [0i32; 16];
        for lane in 0..len {
            start_arr[lane] = start[offset + lane] as i32;
            end_arr[lane] = end[offset + lane] as i32;
        }
        let mut counter = load_i32x16(start_arr);
        let ends = load_i32x16(end_arr);
        let mut active = _mm512_cmplt_epu32_mask(counter, ends) & mask;
        if active == 0 {
            continue;
        }
        // Each active lane contributes exactly its final digest to the output.
        let original = active;
        let mut saved = [_mm512_setzero_si512(); 8];
        let ptr = batch.as_ptr().cast::<u8>();
        let mut words: [__m512i; 16] = core::array::from_fn(|i| {
            // SAFETY: each enabled lane in `active` addresses a distinct 64-byte block in `batch`.
            let v = unsafe {
                _mm512_mask_i32gather_epi32::<4>(
                    _mm512_setzero_si512(),
                    active,
                    stride,
                    ptr.add(i * 4).cast(),
                )
            };
            _mm512_shuffle_epi8(v, swap)
        });
        let fixed4 = _mm512_and_si512(words[4], _mm512_set1_epi32(0xffff0000u32 as i32));
        let half = _mm512_set1_epi32(0xffff);
        // W0..W3 hold the unchanged prefix. The first four rounds depend only on it.
        let prefix = round(
            round(
                round(
                    round(initial, words[0], super::super::K[0]),
                    words[1],
                    super::super::K[1],
                ),
                words[2],
                super::super::K[2],
            ),
            words[3],
            super::super::K[3],
        );
        loop {
            words = chain_address(words, fixed4, counter, half);
            let hash: [__m512i; 8] = compression!(initial, prefix, words);
            let next = _mm512_add_epi32(counter, _mm512_set1_epi32(1));
            let finished = active & _mm512_cmpeq_epi32_mask(next, ends);
            if finished != 0 {
                if finished == original {
                    write_finished::<N>(&hash, batch, &end[offset..], finished);
                    break;
                }
                saved = chain_done::<N>(saved, hash, finished);
                active &= !finished;
                if active == 0 {
                    write_finished::<N>(&saved, batch, &end[offset..], original);
                    break;
                }
            }
            words = chain_value::<N>(words, hash, half);
            counter = next;
        }
    }
}

#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn chain_address(
    mut words: [__m512i; 16],
    fixed4: __m512i,
    counter: __m512i,
    half: __m512i,
) -> [__m512i; 16] {
    words[4] = _mm512_or_si512(fixed4, _mm512_srli_epi32::<16>(counter));
    words[5] = _mm512_or_si512(
        _mm512_slli_epi32::<16>(counter),
        _mm512_and_si512(words[5], half),
    );
    words
}
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn chain_value<const N: usize>(
    mut words: [__m512i; 16],
    hash: [__m512i; 8],
    half: __m512i,
) -> [__m512i; 16] {
    // Digest byte zero starts halfway through W5. Preserve the
    // padding after its last half-word (at W9, W11 or W13).
    words[5] = _mm512_srli_epi32::<16>(hash[0]);
    for i in 1..N / 4 {
        words[5 + i] = _mm512_or_si512(
            _mm512_slli_epi32::<16>(hash[i - 1]),
            _mm512_srli_epi32::<16>(hash[i]),
        );
    }
    words[5 + N / 4] = _mm512_or_si512(
        _mm512_slli_epi32::<16>(hash[N / 4 - 1]),
        _mm512_and_si512(words[5 + N / 4], half),
    );
    words
}
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn chain_done<const N: usize>(
    mut saved: [__m512i; 8],
    hash: [__m512i; 8],
    finished: u16,
) -> [__m512i; 8] {
    for i in 0..N / 4 {
        saved[i] = _mm512_mask_mov_epi32(saved[i], finished, hash[i]);
    }
    saved
}
#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn write_finished<const N: usize>(
    hash: &[__m512i; 8],
    batch: &mut [[u8; 64]],
    ends: &[u32],
    mut lanes: u16,
) {
    let swap = _mm512_broadcast_i32x4(_mm_set_epi32(
        0x0c0d0e0f, 0x08090a0b, 0x04050607, 0x00010203,
    ));
    let mask = lanes;
    while lanes != 0 {
        let lane = lanes.trailing_zeros() as usize;
        batch[lane][18..22].copy_from_slice(&(ends[lane] - 1).to_be_bytes());
        lanes &= lanes - 1;
    }
    for offset in (0..N).step_by(16) {
        let [a, b, c, d] =
            core::array::from_fn(|i| _mm512_shuffle_epi8(hash[offset / 4 + i], swap));
        let rows = transpose_rows(a, b, c, d);
        let width = (N - offset).min(16);
        let mut lanes = mask;
        while lanes != 0 {
            let lane = lanes.trailing_zeros() as usize;
            let [lo, hi] = rows[lane % 4][lane / 4];
            batch[lane][22 + offset..22 + offset + 8].copy_from_slice(&lo.to_ne_bytes());
            if width == 16 {
                batch[lane][22 + offset + 8..22 + offset + 16].copy_from_slice(&hi.to_ne_bytes());
            }
            lanes &= lanes - 1;
        }
    }
}

#[inline]
#[target_feature(enable = "avx512f")]
fn round([a, b, c, d, e, f, g, h]: [__m512i; 8], w: __m512i, k: u32) -> [__m512i; 8] {
    let sum1 = _mm512_ternarylogic_epi32::<0x96>(
        _mm512_ror_epi32::<6>(e),
        _mm512_ror_epi32::<11>(e),
        _mm512_ror_epi32::<25>(e),
    );
    let ch = _mm512_ternarylogic_epi32::<0xca>(e, f, g);
    let t1 = _mm512_add_epi32(
        _mm512_add_epi32(h, sum1),
        _mm512_add_epi32(ch, _mm512_add_epi32(w, _mm512_set1_epi32(k as i32))),
    );
    let sum0 = _mm512_ternarylogic_epi32::<0x96>(
        _mm512_ror_epi32::<2>(a),
        _mm512_ror_epi32::<13>(a),
        _mm512_ror_epi32::<22>(a),
    );
    let maj = _mm512_ternarylogic_epi32::<0xe8>(a, b, c);
    [
        _mm512_add_epi32(t1, _mm512_add_epi32(sum0, maj)),
        a,
        b,
        c,
        _mm512_add_epi32(d, t1),
        e,
        f,
        g,
    ]
}

#[inline]
#[target_feature(enable = "avx512f")]
fn compress(initial: [__m512i; 8], state: [__m512i; 8], w: [__m512i; 16]) -> [__m512i; 8] {
    compression!(initial, state, w)
}

#[inline]
#[target_feature(enable = "avx512f")]
fn compress2(
    initial: [__m512i; 8],
    s0: [__m512i; 8],
    w0: [__m512i; 16],
    s1: [__m512i; 8],
    w1: [__m512i; 16],
) -> ([__m512i; 8], [__m512i; 8]) {
    compression_2x!(initial, s0, w0, s1, w1)
}

#[inline]
#[target_feature(enable = "avx512f")]
fn compress_from5(initial: [__m512i; 8], state: [__m512i; 8], w: [__m512i; 16]) -> [__m512i; 8] {
    compression_from5!(initial, state, w)
}

#[inline]
#[target_feature(enable = "avx512f")]
fn compress2_from5(
    initial: [__m512i; 8],
    s0: [__m512i; 8],
    w0: [__m512i; 16],
    s1: [__m512i; 8],
    w1: [__m512i; 16],
) -> ([__m512i; 8], [__m512i; 8]) {
    compression_2x_from5!(initial, s0, w0, s1, w1)
}

#[target_feature(enable = "avx512f,avx512bw")]
pub(super) fn fors_leaves<const N: usize>(
    state: &[u32; 8],
    sk_seed: &[u8; N],
    adrs: crate::address::Adrs,
    first: u32,
    out: &mut [[u8; N]],
) {
    use crate::address::FORS_PRF;
    let template = crate::hash::short_block(
        &adrs.with_type(FORS_PRF).with_keypair(adrs.keypair),
        sk_seed,
    );
    let base: [__m512i; 16] = core::array::from_fn(|i| {
        _mm512_set1_epi32(i32::from_be_bytes(
            template[4 * i..4 * i + 4].try_into().expect("4-byte chunk of 64-byte block"),
        ))
    });
    let state = state.map(|x| _mm512_set1_epi32(x as i32));
    let change = _mm512_set1_epi32(((adrs.typ as u8 ^ FORS_PRF as u8) as i32) << 16);
    // The address type first changes word two. Both hashes share the first two rounds.
    let prefix = round(
        round(state, base[0], super::super::K[0]),
        base[1],
        super::super::K[1],
    );
    let prefix_prf = round(
        round(prefix, base[2], super::super::K[2]),
        base[3],
        super::super::K[3],
    );
    let prefix_f = round(
        round(
            prefix,
            _mm512_xor_si512(base[2], change),
            super::super::K[2],
        ),
        base[3],
        super::super::K[3],
    );
    let lanes = _mm512_set_epi32(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);
    let half = _mm512_set1_epi32(0xffff);
    let mut offset = 0usize;
    while offset + 16 < out.len() {
        let size1 = (out.len() - (offset + 16)).min(16);
        let mut w0 = base;
        let idx0 = _mm512_add_epi32(lanes, _mm512_set1_epi32((first + offset as u32) as i32));
        w0[4] = _mm512_or_si512(w0[4], _mm512_srli_epi32::<16>(idx0));
        let high0 = _mm512_slli_epi32::<16>(idx0);
        w0[5] = _mm512_or_si512(high0, _mm512_and_si512(w0[5], half));

        let mut w1 = base;
        let idx1 = _mm512_add_epi32(
            lanes,
            _mm512_set1_epi32((first + (offset + 16) as u32) as i32),
        );
        w1[4] = _mm512_or_si512(w1[4], _mm512_srli_epi32::<16>(idx1));
        let high1 = _mm512_slli_epi32::<16>(idx1);
        w1[5] = _mm512_or_si512(high1, _mm512_and_si512(w1[5], half));

        let (prf0, prf1) = compress2(state, prefix_prf, w0, prefix_prf, w1);

        w0[2] = _mm512_xor_si512(w0[2], change);
        w0[5] = _mm512_or_si512(high0, _mm512_srli_epi32::<16>(prf0[0]));
        for k in 1..N / 4 {
            w0[5 + k] = _mm512_or_si512(
                _mm512_slli_epi32::<16>(prf0[k - 1]),
                _mm512_srli_epi32::<16>(prf0[k]),
            );
        }
        w0[5 + N / 4] = _mm512_or_si512(
            _mm512_slli_epi32::<16>(prf0[N / 4 - 1]),
            _mm512_and_si512(w0[5 + N / 4], half),
        );

        w1[2] = _mm512_xor_si512(w1[2], change);
        w1[5] = _mm512_or_si512(high1, _mm512_srli_epi32::<16>(prf1[0]));
        for k in 1..N / 4 {
            w1[5 + k] = _mm512_or_si512(
                _mm512_slli_epi32::<16>(prf1[k - 1]),
                _mm512_srli_epi32::<16>(prf1[k]),
            );
        }
        w1[5 + N / 4] = _mm512_or_si512(
            _mm512_slli_epi32::<16>(prf1[N / 4 - 1]),
            _mm512_and_si512(w1[5 + N / 4], half),
        );

        let (leaf0, leaf1) = compress2(state, prefix_f, w0, prefix_f, w1);
        write_words(&leaf0, &mut out[offset..offset + 16]);
        write_words(&leaf1, &mut out[offset + 16..offset + 16 + size1]);
        offset += 32;
    }
    if offset < out.len() {
        let batch = &mut out[offset..];
        let mut w = base;
        let idx = _mm512_add_epi32(lanes, _mm512_set1_epi32((first + offset as u32) as i32));
        w[4] = _mm512_or_si512(w[4], _mm512_srli_epi32::<16>(idx));
        let high = _mm512_slli_epi32::<16>(idx);
        w[5] = _mm512_or_si512(high, _mm512_and_si512(w[5], half));
        let prf = compress(state, prefix_prf, w);
        w[2] = _mm512_xor_si512(w[2], change);
        w[5] = _mm512_or_si512(high, _mm512_srli_epi32::<16>(prf[0]));
        for k in 1..N / 4 {
            w[5 + k] = _mm512_or_si512(
                _mm512_slli_epi32::<16>(prf[k - 1]),
                _mm512_srli_epi32::<16>(prf[k]),
            );
        }
        w[5 + N / 4] = _mm512_or_si512(
            _mm512_slli_epi32::<16>(prf[N / 4 - 1]),
            _mm512_and_si512(w[5 + N / 4], half),
        );
        let leaf = compress(state, prefix_f, w);
        write_words(&leaf, batch);
    }
}

// Compute 1 << height FORS leaves (height in 4..=7, N == 16) and reduce levels
// 1..=height - 4 in transposed __m512i registers using 32-lane SHA-256 and 5-round
// uniform ADRS prefixes, writing the remaining 16 nodes to out.
#[target_feature(enable = "avx512f,avx512bw")]
pub(super) fn fors_subtree_16(
    state: &[u32; 8],
    sk_seed: &[u8; 16],
    adrs: crate::address::Adrs,
    index: u32,
    height: u32,
    out: &mut [[u8; 16]; 16],
) {
    use crate::address::FORS_PRF;
    debug_assert!((4..=7).contains(&height));
    let groups = 1usize << (height - 4);
    let first_leaf = index << height;

    let template = crate::hash::short_block(
        &adrs.with_type(FORS_PRF).with_keypair(adrs.keypair),
        sk_seed,
    );
    let base: [__m512i; 16] = core::array::from_fn(|i| {
        _mm512_set1_epi32(i32::from_be_bytes(
            template[4 * i..4 * i + 4]
                .try_into()
                .expect("4-byte chunk of 64-byte block"),
        ))
    });
    let init = state.map(|x| _mm512_set1_epi32(x as i32));
    let change = _mm512_set1_epi32(((adrs.typ as u8 ^ FORS_PRF as u8) as i32) << 16);
    let prefix = round(
        round(init, base[0], super::super::K[0]),
        base[1],
        super::super::K[1],
    );
    let prefix_prf = round(
        round(prefix, base[2], super::super::K[2]),
        base[3],
        super::super::K[3],
    );
    let prefix_f = round(
        round(
            prefix,
            _mm512_xor_si512(base[2], change),
            super::super::K[2],
        ),
        base[3],
        super::super::K[3],
    );
    let lanes = _mm512_set_epi32(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);
    let half = _mm512_set1_epi32(0xffff);

    let mut nodes = [[_mm512_setzero_si512(); 4]; 8];
    let mut g = 0usize;
    while g + 1 < groups {
        let mut w0 = base;
        let idx0 = _mm512_add_epi32(lanes, _mm512_set1_epi32((first_leaf + (g * 16) as u32) as i32));
        w0[4] = _mm512_or_si512(w0[4], _mm512_srli_epi32::<16>(idx0));
        let high0 = _mm512_slli_epi32::<16>(idx0);
        w0[5] = _mm512_or_si512(high0, _mm512_and_si512(w0[5], half));

        let mut w1 = base;
        let idx1 = _mm512_add_epi32(
            lanes,
            _mm512_set1_epi32((first_leaf + ((g + 1) * 16) as u32) as i32),
        );
        w1[4] = _mm512_or_si512(w1[4], _mm512_srli_epi32::<16>(idx1));
        let high1 = _mm512_slli_epi32::<16>(idx1);
        w1[5] = _mm512_or_si512(high1, _mm512_and_si512(w1[5], half));

        let (prf0, prf1) = compress2(init, prefix_prf, w0, prefix_prf, w1);

        w0[2] = _mm512_xor_si512(w0[2], change);
        w0[5] = _mm512_or_si512(high0, _mm512_srli_epi32::<16>(prf0[0]));
        w0[6] = _mm512_or_si512(_mm512_slli_epi32::<16>(prf0[0]), _mm512_srli_epi32::<16>(prf0[1]));
        w0[7] = _mm512_or_si512(_mm512_slli_epi32::<16>(prf0[1]), _mm512_srli_epi32::<16>(prf0[2]));
        w0[8] = _mm512_or_si512(_mm512_slli_epi32::<16>(prf0[2]), _mm512_srli_epi32::<16>(prf0[3]));
        w0[9] = _mm512_or_si512(_mm512_slli_epi32::<16>(prf0[3]), _mm512_and_si512(w0[9], half));

        w1[2] = _mm512_xor_si512(w1[2], change);
        w1[5] = _mm512_or_si512(high1, _mm512_srli_epi32::<16>(prf1[0]));
        w1[6] = _mm512_or_si512(_mm512_slli_epi32::<16>(prf1[0]), _mm512_srli_epi32::<16>(prf1[1]));
        w1[7] = _mm512_or_si512(_mm512_slli_epi32::<16>(prf1[1]), _mm512_srli_epi32::<16>(prf1[2]));
        w1[8] = _mm512_or_si512(_mm512_slli_epi32::<16>(prf1[2]), _mm512_srli_epi32::<16>(prf1[3]));
        w1[9] = _mm512_or_si512(_mm512_slli_epi32::<16>(prf1[3]), _mm512_and_si512(w1[9], half));

        let (leaf0, leaf1) = compress2(init, prefix_f, w0, prefix_f, w1);
        nodes[g] = [leaf0[0], leaf0[1], leaf0[2], leaf0[3]];
        nodes[g + 1] = [leaf1[0], leaf1[1], leaf1[2], leaf1[3]];
        g += 2;
    }
    if g < groups {
        let mut w = base;
        let idx = _mm512_add_epi32(lanes, _mm512_set1_epi32((first_leaf + (g * 16) as u32) as i32));
        w[4] = _mm512_or_si512(w[4], _mm512_srli_epi32::<16>(idx));
        let high = _mm512_slli_epi32::<16>(idx);
        w[5] = _mm512_or_si512(high, _mm512_and_si512(w[5], half));
        let prf = compress(init, prefix_prf, w);
        w[2] = _mm512_xor_si512(w[2], change);
        w[5] = _mm512_or_si512(high, _mm512_srli_epi32::<16>(prf[0]));
        w[6] = _mm512_or_si512(_mm512_slli_epi32::<16>(prf[0]), _mm512_srli_epi32::<16>(prf[1]));
        w[7] = _mm512_or_si512(_mm512_slli_epi32::<16>(prf[1]), _mm512_srli_epi32::<16>(prf[2]));
        w[8] = _mm512_or_si512(_mm512_slli_epi32::<16>(prf[2]), _mm512_srli_epi32::<16>(prf[3]));
        w[9] = _mm512_or_si512(_mm512_slli_epi32::<16>(prf[3]), _mm512_and_si512(w[9], half));
        let leaf = compress(init, prefix_f, w);
        nodes[g] = [leaf[0], leaf[1], leaf[2], leaf[3]];
    }

    let even_idx = _mm512_set_epi32(30, 28, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 2, 0);
    let odd_idx = _mm512_set_epi32(31, 29, 27, 25, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 1);

    let mut cur_groups = groups;
    for level in 1..=(height - 4) {
        let next_groups = cur_groups / 2;
        let first_parent = index << (height - level);
        let pair_tpl =
            crate::hash::pair_block(&adrs.with_word2(level).with_word3(0), &[0u8; 16], &[0u8; 16]);
        let pbase: [__m512i; 16] = core::array::from_fn(|i| {
            _mm512_set1_epi32(i32::from_be_bytes(
                pair_tpl[4 * i..4 * i + 4]
                    .try_into()
                    .expect("4-byte chunk of 64-byte block"),
            ))
        });
        let p4 = round(
            round(
                round(
                    round(init, pbase[0], super::super::K[0]),
                    pbase[1],
                    super::super::K[1],
                ),
                pbase[2],
                super::super::K[2],
            ),
            pbase[3],
            super::super::K[3],
        );

        #[inline]
        #[target_feature(enable = "avx512f,avx512bw")]
        fn pack_children(
            pbase: [__m512i; 16],
            lanes: __m512i,
            even_idx: __m512i,
            odd_idx: __m512i,
            left_g: &[__m512i; 4],
            right_g: &[__m512i; 4],
            idx_base: u32,
        ) -> [__m512i; 16] {
            let mut w = pbase;
            let indices = _mm512_add_epi32(lanes, _mm512_set1_epi32(idx_base as i32));
            w[4] = _mm512_or_si512(w[4], _mm512_srli_epi32::<16>(indices));
            let mut high = _mm512_slli_epi32::<16>(indices);
            for k in 0..4 {
                let lw = _mm512_permutex2var_epi32(left_g[k], even_idx, right_g[k]);
                w[5 + k] = _mm512_or_si512(high, _mm512_srli_epi32::<16>(lw));
                high = _mm512_slli_epi32::<16>(lw);
            }
            for k in 0..4 {
                let rw = _mm512_permutex2var_epi32(left_g[k], odd_idx, right_g[k]);
                w[9 + k] = _mm512_or_si512(high, _mm512_srli_epi32::<16>(rw));
                high = _mm512_slli_epi32::<16>(rw);
            }
            w[13] = _mm512_or_si512(high, w[13]);
            w
        }

        let mut pg = 0usize;
        while pg + 1 < next_groups {
            let i0 = first_parent + (pg * 16) as u32;
            let i1 = first_parent + ((pg + 1) * 16) as u32;
            let w0 = pack_children(pbase, lanes, even_idx, odd_idx, &nodes[2 * pg], &nodes[2 * pg + 1], i0);
            let w1 = pack_children(pbase, lanes, even_idx, odd_idx, &nodes[2 * pg + 2], &nodes[2 * pg + 3], i1);
            let (o0, o1) = if (i0 >> 16) == ((i1 + 15) >> 16) {
                let p5 = round(p4, w0[4], super::super::K[4]);
                compress2_from5(init, p5, w0, p5, w1)
            } else {
                compress2(init, p4, w0, p4, w1)
            };
            nodes[pg] = [o0[0], o0[1], o0[2], o0[3]];
            nodes[pg + 1] = [o1[0], o1[1], o1[2], o1[3]];
            pg += 2;
        }
        if pg < next_groups {
            let i0 = first_parent + (pg * 16) as u32;
            let w0 = pack_children(pbase, lanes, even_idx, odd_idx, &nodes[2 * pg], &nodes[2 * pg + 1], i0);
            let o0 = if (i0 >> 16) == ((i0 + 15) >> 16) {
                let p5 = round(p4, w0[4], super::super::K[4]);
                compress_from5(init, p5, w0)
            } else {
                compress(init, p4, w0)
            };
            nodes[pg] = [o0[0], o0[1], o0[2], o0[3]];
        }
        cur_groups = next_groups;
    }

    let final_state = [
        nodes[0][0],
        nodes[0][1],
        nodes[0][2],
        nodes[0][3],
        _mm512_setzero_si512(),
        _mm512_setzero_si512(),
        _mm512_setzero_si512(),
        _mm512_setzero_si512(),
    ];
    write_words(&final_state, out);
}

#[target_feature(enable = "avx512f,avx512bw")]
pub(super) fn fors_parents<const N: usize>(
    state: &[u32; 8],
    adrs: crate::address::Adrs,
    first: u32,
    values: &mut [[u8; N]],
    count: usize,
) {
    // With N=16 the two 16-byte children fit in a single continuation block.
    let template = crate::hash::pair_block(&adrs.with_word3(0), &[0u8; N], &[0u8; N]);
    let base: [__m512i; 16] = core::array::from_fn(|i| {
        _mm512_set1_epi32(i32::from_be_bytes(
            template[4 * i..4 * i + 4].try_into().expect("4-byte chunk of 64-byte block"),
        ))
    });
    let state = state.map(|x| _mm512_set1_epi32(x as i32));
    let prefix = round(
        round(
            round(
                round(state, base[0], super::super::K[0]),
                base[1],
                super::super::K[1],
            ),
            base[2],
            super::super::K[2],
        ),
        base[3],
        super::super::K[3],
    );
    let lanes = _mm512_set_epi32(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);
    let children = _mm512_slli_epi32::<3>(lanes);
    let swap = _mm512_broadcast_i32x4(_mm_set_epi32(
        0x0c0d0e0f, 0x08090a0b, 0x04050607, 0x00010203,
    ));
    for j in (0..count).step_by(16) {
        let active = (count - j).min(16);
        let mask = u16::MAX >> (16 - active);
        let first_j = first + j as u32;
        let indices = _mm512_add_epi32(lanes, _mm512_set1_epi32(first_j as i32));
        let mut w = base;
        w[4] = _mm512_or_si512(w[4], _mm512_srli_epi32::<16>(indices));
        let mut high = _mm512_slli_epi32::<16>(indices);
        for k in 0..8 {
            // SAFETY: `values` holds at least `2 * count` 16-byte nodes, so each active lane reads in bounds.
            let input = unsafe {
                let ptr = values.as_ptr().cast::<u8>().add(32 * j + 4 * k);
                _mm512_mask_i32gather_epi32::<4>(_mm512_setzero_si512(), mask, children, ptr.cast())
            };
            let word = _mm512_shuffle_epi8(input, swap);
            w[5 + k] = _mm512_or_si512(high, _mm512_srli_epi32::<16>(word));
            high = _mm512_slli_epi32::<16>(word);
        }
        w[13] = _mm512_or_si512(high, w[13]);
        let output = if (first_j >> 16) == ((first_j + (active - 1) as u32) >> 16) {
            let prefix5 = round(prefix, w[4], super::super::K[4]);
            compress_from5(state, prefix5, w)
        } else {
            compress(state, prefix, w)
        };
        write_words(&output, &mut values[j..count.min(j + 16)]);
    }
}

#[target_feature(enable = "avx512f,avx512bw")]
pub(super) fn key_digests<const N: usize, const L: usize>(
    seed: &[u32; 8],
    inputs: &[[u8; L]],
    out: &mut [[u8; N]],
) {
    let mut state = seed.map(|v| _mm512_set1_epi32(v as i32));
    let mask = u16::MAX >> (16 - inputs.len());
    let lanes = _mm512_set_epi32(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);
    let stride = _mm512_mullo_epi32(lanes, _mm512_set1_epi32((L / 4) as i32));
    let swap = _mm512_broadcast_i32x4(_mm_set_epi32(
        0x0c0d0e0f, 0x08090a0b, 0x04050607, 0x00010203,
    ));
    for off in (0..L).step_by(64) {
        // SAFETY: `mask` enables only lanes `0..inputs.len()` and `off + 4 * i + 4 <= L`.
        let words = core::array::from_fn(|i| unsafe {
            _mm512_shuffle_epi8(
                _mm512_mask_i32gather_epi32::<4>(
                    _mm512_setzero_si512(),
                    mask,
                    stride,
                    inputs.as_ptr().cast::<u8>().add(off + 4 * i).cast(),
                ),
                swap,
            )
        });
        let prefix = round(
            round(
                round(
                    round(state, words[0], super::super::K[0]),
                    words[1],
                    super::super::K[1],
                ),
                words[2],
                super::super::K[2],
            ),
            words[3],
            super::super::K[3],
        );
        state = compress(state, prefix, words);
    }
    write_words(&state, out);
}

#[target_feature(enable = "avx512f,avx512bw")]
pub(super) fn wots_endpoints<const N: usize, const L: usize>(
    state: &[u32; 8],
    sk_seed: &[u8; N],
    adrs: crate::address::Adrs,
    first: u32,
    out: &mut [[u8; L]],
) {
    use crate::address::{WOTS_HASH, WOTS_PRF};
    let template = crate::hash::short_block(&adrs.with_type(WOTS_PRF), sk_seed);
    let base: [__m512i; 16] = core::array::from_fn(|i| {
        _mm512_set1_epi32(i32::from_be_bytes(
            template[4 * i..4 * i + 4].try_into().expect("4-byte chunk of 64-byte block"),
        ))
    });
    let initial = state.map(|x| _mm512_set1_epi32(x as i32));
    let lanes = _mm512_set_epi32(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);
    let half = _mm512_set1_epi32(0xffff);
    let change = _mm512_set1_epi32(((WOTS_HASH ^ WOTS_PRF) << 16) as i32);
    let len = 2 * N + crate::params::LEN2;
    let total = len * out.len();
    let first_two = round(
        round(initial, base[0], super::super::K[0]),
        base[1],
        super::super::K[1],
    );

    let mut at = 0usize;
    while at + 16 < total {
        let at0 = at;
        let at1 = at + 16;
        let used1 = 16.min(total - at1);

        let mut w0 = base;
        let chain0 = _mm512_add_epi32(lanes, _mm512_set1_epi32((at0 % len) as i32));
        let cross0 = _mm512_cmpge_epi32_mask(chain0, _mm512_set1_epi32(len as i32));
        let first_key0 = _mm512_set1_epi32((first + (at0 / len) as u32) as i32);
        let key0 = _mm512_mask_add_epi32(first_key0, cross0, first_key0, _mm512_set1_epi32(1));
        let chain0 = _mm512_mask_sub_epi32(chain0, cross0, chain0, _mm512_set1_epi32(len as i32));
        w0[2] = _mm512_or_si512(w0[2], _mm512_srli_epi32::<16>(key0));
        w0[3] = _mm512_slli_epi32::<16>(key0);
        w0[4] = _mm512_slli_epi32::<16>(chain0);
        let prf_s0 = round(
            round(first_two, w0[2], super::super::K[2]),
            w0[3],
            super::super::K[3],
        );

        let mut w1 = base;
        let chain1 = _mm512_add_epi32(lanes, _mm512_set1_epi32((at1 % len) as i32));
        let cross1 = _mm512_cmpge_epi32_mask(chain1, _mm512_set1_epi32(len as i32));
        let first_key1 = _mm512_set1_epi32((first + (at1 / len) as u32) as i32);
        let key1 = _mm512_mask_add_epi32(first_key1, cross1, first_key1, _mm512_set1_epi32(1));
        let chain1 = _mm512_mask_sub_epi32(chain1, cross1, chain1, _mm512_set1_epi32(len as i32));
        w1[2] = _mm512_or_si512(w1[2], _mm512_srli_epi32::<16>(key1));
        w1[3] = _mm512_slli_epi32::<16>(key1);
        w1[4] = _mm512_slli_epi32::<16>(chain1);
        let prf_s1 = round(
            round(first_two, w1[2], super::super::K[2]),
            w1[3],
            super::super::K[3],
        );

        let (mut hash0, mut hash1) = compression_2x!(initial, prf_s0, w0, prf_s1, w1);
        w0[2] = _mm512_xor_si512(w0[2], change);
        let prefix0 = round(
            round(first_two, w0[2], super::super::K[2]),
            w0[3],
            super::super::K[3],
        );
        w1[2] = _mm512_xor_si512(w1[2], change);
        let prefix1 = round(
            round(first_two, w1[2], super::super::K[2]),
            w1[3],
            super::super::K[3],
        );

        for t in 0..15 {
            let t_hi = _mm512_set1_epi32(t << 16);
            w0[5] = _mm512_or_si512(t_hi, _mm512_srli_epi32::<16>(hash0[0]));
            w1[5] = _mm512_or_si512(t_hi, _mm512_srli_epi32::<16>(hash1[0]));
            for j in 1..N / 4 {
                w0[5 + j] = _mm512_or_si512(
                    _mm512_slli_epi32::<16>(hash0[j - 1]),
                    _mm512_srli_epi32::<16>(hash0[j]),
                );
                w1[5 + j] = _mm512_or_si512(
                    _mm512_slli_epi32::<16>(hash1[j - 1]),
                    _mm512_srli_epi32::<16>(hash1[j]),
                );
            }
            w0[5 + N / 4] = _mm512_or_si512(
                _mm512_slli_epi32::<16>(hash0[N / 4 - 1]),
                _mm512_and_si512(w0[5 + N / 4], half),
            );
            w1[5 + N / 4] = _mm512_or_si512(
                _mm512_slli_epi32::<16>(hash1[N / 4 - 1]),
                _mm512_and_si512(w1[5 + N / 4], half),
            );
            (hash0, hash1) = compression_2x!(initial, prefix0, w0, prefix1, w1);
        }

        let mut values0 = [[0u8; N]; 16];
        write_words(&hash0, &mut values0);
        let k0 = at0 / len;
        let s0 = at0 % len;
        let fw0 = 16.min(len - s0);
        let p0 = 22 + s0 * N;
        out[k0][p0..p0 + fw0 * N].copy_from_slice(values0[..fw0].as_flattened());
        if fw0 < 16 {
            out[k0 + 1][22..22 + (16 - fw0) * N].copy_from_slice(values0[fw0..16].as_flattened());
        }

        let mut values1 = [[0u8; N]; 16];
        write_words(&hash1, &mut values1[..used1]);
        let k1 = at1 / len;
        let s1 = at1 % len;
        let fw1 = used1.min(len - s1);
        let p1 = 22 + s1 * N;
        out[k1][p1..p1 + fw1 * N].copy_from_slice(values1[..fw1].as_flattened());
        if fw1 < used1 {
            out[k1 + 1][22..22 + (used1 - fw1) * N]
                .copy_from_slice(values1[fw1..used1].as_flattened());
        }

        at += 32;
    }

    if at < total {
        let used = total - at;
        let mut w = base;
        let chain = _mm512_add_epi32(lanes, _mm512_set1_epi32((at % len) as i32));
        let cross = _mm512_cmpge_epi32_mask(chain, _mm512_set1_epi32(len as i32));
        let first_key = _mm512_set1_epi32((first + (at / len) as u32) as i32);
        let key = _mm512_mask_add_epi32(first_key, cross, first_key, _mm512_set1_epi32(1));
        let chain = _mm512_mask_sub_epi32(chain, cross, chain, _mm512_set1_epi32(len as i32));
        w[2] = _mm512_or_si512(w[2], _mm512_srli_epi32::<16>(key));
        w[3] = _mm512_slli_epi32::<16>(key);
        w[4] = _mm512_slli_epi32::<16>(chain);
        let prf = round(
            round(first_two, w[2], super::super::K[2]),
            w[3],
            super::super::K[3],
        );
        let mut hash: [__m512i; 8] = compression!(initial, prf, w);
        w[2] = _mm512_xor_si512(w[2], change);
        let prefix = round(
            round(first_two, w[2], super::super::K[2]),
            w[3],
            super::super::K[3],
        );
        for t in 0..15 {
            w[5] = _mm512_or_si512(_mm512_set1_epi32(t << 16), _mm512_srli_epi32::<16>(hash[0]));
            for j in 1..N / 4 {
                w[5 + j] = _mm512_or_si512(
                    _mm512_slli_epi32::<16>(hash[j - 1]),
                    _mm512_srli_epi32::<16>(hash[j]),
                );
            }
            w[5 + N / 4] = _mm512_or_si512(
                _mm512_slli_epi32::<16>(hash[N / 4 - 1]),
                _mm512_and_si512(w[5 + N / 4], half),
            );
            hash = compression!(initial, prefix, w);
        }

        let key = at / len;
        let slot = at % len;
        let first_width = used.min(len - slot);
        let mut values = [[0u8; N]; 16];
        write_words(&hash, &mut values[..used]);
        let pos = 22 + slot * N;
        out[key][pos..pos + first_width * N].copy_from_slice(values[..first_width].as_flattened());
        if first_width < used {
            out[key + 1][22..22 + (used - first_width) * N]
                .copy_from_slice(values[first_width..used].as_flattened());
        }
    }
}

#[target_feature(enable = "avx512f,avx512bw")]
pub(super) fn recover<const N: usize>(
    state: &[u32; 8],
    adrs: crate::address::Adrs,
    sig: &[u8],
    digits: &[u32],
    out: &mut [[u8; 64]],
) {
    use crate::params::LEN_MAX;
    let mut counts = [0usize; 16];
    for &d in digits {
        counts[d as usize] += 1;
    }
    let mut at = [0usize; 16];
    for j in 1..16 {
        at[j] = at[j - 1] + counts[j - 1];
    }
    let mut order = [0usize; LEN_MAX];
    for (i, &digit) in digits.iter().enumerate() {
        order[at[digit as usize]] = i;
        at[digit as usize] += 1;
    }
    // A chain with start 15 already holds its endpoint.
    let workload = digits.len() - counts[15];
    for &i in &order[workload..digits.len()] {
        out[i][22..22 + N].copy_from_slice(&sig[N * i..N * (i + 1)]);
    }
    let template = crate::hash::short_block(&adrs.with_word2(0).with_word3(0), &[0u8; N]);
    let mut w: [__m512i; 16] = core::array::from_fn(|i| {
        _mm512_set1_epi32(i32::from_be_bytes(
            template[4 * i..4 * i + 4].try_into().expect("4-byte chunk of 64-byte block"),
        ))
    });
    let initial = state.map(|x| _mm512_set1_epi32(x as i32));
    let prefix = round(
        round(
            round(
                round(initial, w[0], super::super::K[0]),
                w[1],
                super::super::K[1],
            ),
            w[2],
            super::super::K[2],
        ),
        w[3],
        super::super::K[3],
    );
    let half = _mm512_set1_epi32(0xffff);
    let swap = _mm512_broadcast_i32x4(_mm_set_epi32(
        0x0c0d0e0f, 0x08090a0b, 0x04050607, 0x00010203,
    ));
    let mut indices = [0i32; 16];
    let mut starts = [0i32; 16];
    let mut counter = _mm512_setzero_si512();
    let mut active = 0u16;
    let mut next = 0;
    let mut hash = [_mm512_setzero_si512(); 8];
    // Longest chains enter first. Refill a lane as soon as its endpoint is stored.
    while active != 0 || next < workload {
        let mut assigned = 0u16;
        while active != u16::MAX && next < workload {
            let lane = (!active).trailing_zeros() as usize;
            let i = order[next];
            next += 1;
            indices[lane] = i as i32;
            starts[lane] = digits[i] as i32;
            active |= 1 << lane;
            assigned |= 1 << lane;
        }
        if assigned != 0 {
            let idx = load_i32x16(indices);
            counter = _mm512_mask_mov_epi32(counter, assigned, load_i32x16(starts));
            let off = _mm512_mullo_epi32(idx, _mm512_set1_epi32(N as i32));
            let mut off_j = 0usize;
            for slot in &mut hash[..N / 4] {
                // SAFETY: only newly assigned lanes read within `sig[..len * N]`.
                let input = unsafe {
                    _mm512_mask_i32gather_epi32::<1>(
                        _mm512_setzero_si512(),
                        assigned,
                        off,
                        sig.as_ptr().add(off_j).cast(),
                    )
                };
                *slot = _mm512_mask_mov_epi32(*slot, assigned, _mm512_shuffle_epi8(input, swap));
                off_j += 4;
            }
            w[4] = _mm512_slli_epi32::<16>(idx);
        }
        w[5] = _mm512_or_si512(
            _mm512_slli_epi32::<16>(counter),
            _mm512_srli_epi32::<16>(hash[0]),
        );
        for j in 1..N / 4 {
            w[5 + j] = _mm512_or_si512(
                _mm512_slli_epi32::<16>(hash[j - 1]),
                _mm512_srli_epi32::<16>(hash[j]),
            );
        }
        w[5 + N / 4] = _mm512_or_si512(
            _mm512_slli_epi32::<16>(hash[N / 4 - 1]),
            _mm512_and_si512(w[5 + N / 4], half),
        );
        hash = compression!(initial, prefix, w);
        counter = _mm512_add_epi32(counter, _mm512_set1_epi32(1));
        let finished = active & _mm512_cmpeq_epi32_mask(counter, _mm512_set1_epi32(15));
        if finished != 0 {
            let mut values = [[0u8; N]; 16];
            write_words(&hash, &mut values);
            let mut lanes = finished;
            while lanes != 0 {
                let lane = lanes.trailing_zeros() as usize;
                out[indices[lane] as usize][22..22 + N].copy_from_slice(&values[lane]);
                lanes &= lanes - 1;
            }
            active &= !finished;
        }
    }
}

#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn write_words<const N: usize>(state: &[__m512i; 8], out: &mut [[u8; N]]) {
    let swap = _mm512_broadcast_i32x4(_mm_set_epi32(
        0x0c0d0e0f, 0x08090a0b, 0x04050607, 0x00010203,
    ));
    for offset in (0..N).step_by(16) {
        let [a, b, c, d] =
            core::array::from_fn(|i| _mm512_shuffle_epi8(state[offset / 4 + i], swap));
        let rows = transpose_rows(a, b, c, d);
        let width = (N - offset).min(16);
        for (j, row) in out.iter_mut().enumerate() {
            let [lo, hi] = rows[j % 4][j / 4];
            row[offset..offset + 8].copy_from_slice(&lo.to_ne_bytes());
            if width == 16 {
                row[offset + 8..offset + 16].copy_from_slice(&hi.to_ne_bytes());
            }
        }
    }
}

#[inline]
#[target_feature(enable = "avx512f,avx512bw")]
fn transpose_rows(a: __m512i, b: __m512i, c: __m512i, d: __m512i) -> [[[u64; 2]; 4]; 4] {
    let ab0 = _mm512_unpacklo_epi32(a, b);
    let ab1 = _mm512_unpackhi_epi32(a, b);
    let cd0 = _mm512_unpacklo_epi32(c, d);
    let cd1 = _mm512_unpackhi_epi32(c, d);
    let groups = [
        _mm512_unpacklo_epi64(ab0, cd0),
        _mm512_unpackhi_epi64(ab0, cd0),
        _mm512_unpacklo_epi64(ab1, cd1),
        _mm512_unpackhi_epi64(ab1, cd1),
    ];
    // Each group holds four 16-byte rows as [lo_u64, hi_u64]. The first group
    // holds lanes 0, 4, 8 and 12, the second lanes 1, 5, 9 and 13, and so on.
    macro_rules! lane2 {
        ($q:expr) => {{
            let q = $q;
            [
                _mm_extract_epi64::<0>(q) as u64,
                _mm_extract_epi64::<1>(q) as u64,
            ]
        }};
    }
    macro_rules! group4 {
        ($v:expr) => {{
            let v = $v;
            [
                lane2!(_mm512_extracti32x4_epi32::<0>(v)),
                lane2!(_mm512_extracti32x4_epi32::<1>(v)),
                lane2!(_mm512_extracti32x4_epi32::<2>(v)),
                lane2!(_mm512_extracti32x4_epi32::<3>(v)),
            ]
        }};
    }
    [
        group4!(groups[0]),
        group4!(groups[1]),
        group4!(groups[2]),
        group4!(groups[3]),
    ]
}
