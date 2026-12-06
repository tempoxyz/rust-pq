//! How many SHA-256 compressions per second does SHA-NI give when S independent
//! streams are interleaved? Each stream is a chain: digest -> next block.
use core::arch::x86_64::*;
use std::hint::black_box;

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// One compression of S independent blocks from a shared initial state.
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
unsafe fn compress<const S: usize>(init: [__m128i; 2], blocks: &[[u8; 64]; S]) -> [[__m128i; 2]; S] {
    let mask = _mm_set_epi64x(0x0c0d0e0f08090a0bu64 as i64, 0x0405060700010203u64 as i64);
    let mut abef = [init[0]; S];
    let mut cdgh = [init[1]; S];
    let mut m = [[_mm_setzero_si128(); 4]; S];
    for s in 0..S {
        for i in 0..4 {
            m[s][i] = _mm_shuffle_epi8(_mm_loadu_si128(blocks[s].as_ptr().add(16 * i) as *const __m128i), mask);
        }
    }
    for g in 0..16 {
        let k = _mm_loadu_si128(K.as_ptr().add(4 * g) as *const __m128i);
        for s in 0..S {
            let w = m[s][g % 4];
            let x = _mm_add_epi32(w, k);
            cdgh[s] = _mm_sha256rnds2_epu32(cdgh[s], abef[s], x);
            abef[s] = _mm_sha256rnds2_epu32(abef[s], cdgh[s], _mm_shuffle_epi32(x, 0x0e));
            if g < 12 {
                // w[g+4] from w[g], w[g+1], w[g+2], w[g+3]
                let a = m[s][g % 4];
                let b = m[s][(g + 1) % 4];
                let c = m[s][(g + 2) % 4];
                let d = m[s][(g + 3) % 4];
                let t = _mm_sha256msg1_epu32(a, b);
                let t = _mm_add_epi32(t, _mm_alignr_epi8(d, c, 4));
                m[s][g % 4] = _mm_sha256msg2_epu32(t, d);
            }
        }
    }
    let mut out = [[_mm_setzero_si128(); 2]; S];
    for s in 0..S {
        out[s] = [_mm_add_epi32(abef[s], init[0]), _mm_add_epi32(cdgh[s], init[1])];
    }
    out
}

#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
unsafe fn digest_bytes(st: [__m128i; 2]) -> [u8; 32] {
    // abef/cdgh -> a..h big-endian
    let mask = _mm_set_epi64x(0x0c0d0e0f08090a0bu64 as i64, 0x0405060700010203u64 as i64);
    let t = _mm_shuffle_epi32(st[0], 0x1b); // feba
    let u = _mm_shuffle_epi32(st[1], 0xb1); // dchg
    let abcd = _mm_blend_epi16(t, u, 0xf0);
    let efgh = _mm_alignr_epi8(u, t, 8);
    let mut o = [0u8; 32];
    _mm_storeu_si128(o.as_mut_ptr() as *mut __m128i, _mm_shuffle_epi8(abcd, mask));
    _mm_storeu_si128(o.as_mut_ptr().add(16) as *mut __m128i, _mm_shuffle_epi8(efgh, mask));
    o
}

#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
unsafe fn init() -> [__m128i; 2] {
    let iv: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    let abcd = _mm_loadu_si128(iv.as_ptr() as *const __m128i);
    let efgh = _mm_loadu_si128(iv.as_ptr().add(4) as *const __m128i);
    let t = _mm_shuffle_epi32(abcd, 0xb1);
    let u = _mm_shuffle_epi32(efgh, 0x1b);
    [_mm_alignr_epi8(t, u, 8), _mm_blend_epi16(u, t, 0xf0)]
}

#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
unsafe fn run<const S: usize>(steps: usize) -> f64 {
    let iv = init();
    // correctness: "abc"
    let mut b = [0u8; 64];
    b[..3].copy_from_slice(b"abc");
    b[3] = 0x80;
    b[63] = 24;
    let d = digest_bytes(compress::<S>(iv, &[b; S])[S - 1]);
    assert_eq!(&d[..4], &[0xba, 0x78, 0x16, 0xbf], "wrong digest");
    // chains shaped like WOTS: 22 address bytes, 16 value bytes, padding
    let mut blocks = [[0u8; 64]; S];
    for s in 0..S {
        blocks[s][0] = s as u8;
        blocks[s][38] = 0x80;
        blocks[s][62] = 0x03;
        blocks[s][63] = 0x30;
    }
    let t = std::time::Instant::now();
    for i in 0..steps {
        let out = compress::<S>(iv, black_box(&blocks));
        for s in 0..S {
            let d = digest_bytes(out[s]);
            blocks[s][22..38].copy_from_slice(&d[..16]);
            blocks[s][21] = i as u8;
        }
    }
    black_box(&blocks);
    t.elapsed().as_nanos() as f64 / (steps * S) as f64
}

fn main() {
    assert!(is_x86_feature_detected!("sha"));
    unsafe {
        for _ in 0..2 {
            println!(
                "ns per hash: S=1 {:.2} | S=2 {:.2} | S=3 {:.2} | S=4 {:.2} | S=6 {:.2} | S=8 {:.2} | S=12 {:.2} | S=16 {:.2}",
                run::<1>(2_000_000), run::<2>(1_000_000), run::<3>(700_000), run::<4>(500_000),
                run::<6>(350_000), run::<8>(250_000), run::<12>(170_000), run::<16>(125_000)
            );
        }
    }
}
