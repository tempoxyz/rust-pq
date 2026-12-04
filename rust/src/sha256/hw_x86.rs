//! SHA-256 on the x86 SHA extensions (SHA-NI), for the `hw-sha2` build on x86-64.
//!
//! The counterpart of the Arm backend `super::hw`: used when the CPU has
//! `sha`, `ssse3` and `sse4.1`, tested once at run time; otherwise the portable code runs.
//! The test depends only on the CPU, never on the data being hashed, and the
//! instructions take the same time whatever their operands.
//!
//! The kernel follows RustCrypto sha2 (src/sha256/x86_shani.rs): SHA256RNDS2
//! works on the state as ABEF/CDGH rather than the digest's ABCD/EFGH, so the
//! state is shuffled on entry and back on exit, once per call rather than per
//! block. See LICENSE-MIT-RustCrypto in the crate root.
//!
//! The Lean proofs of this build are of its translation as extracted on
//! AArch64, which does not contain this module: on x86-64 the code here is
//! checked by differential tests (`tests/compress.rs`), not by the proofs.
//! Build with `--cfg slhdsa_portable_sha256` to turn this backend off.
use core::arch::x86_64::*;

/// Whether this CPU has the instructions. A compile-time answer where the
/// target guarantees them, or where there is no operating system to ask;
/// otherwise `std` asks once and caches the answer.
#[inline]
pub fn available() -> bool {
    #[cfg(slhdsa_portable_sha256)]
    {
        false
    }
    #[cfg(all(
        not(slhdsa_portable_sha256),
        any(target_os = "none", all(target_feature = "sha", target_feature = "ssse3", target_feature = "sse4.1"))
    ))]
    {
        cfg!(all(target_feature = "sha", target_feature = "ssse3", target_feature = "sse4.1"))
    }
    #[cfg(all(
        not(slhdsa_portable_sha256),
        not(any(target_os = "none", all(target_feature = "sha", target_feature = "ssse3", target_feature = "sse4.1")))
    ))]
    {
        std::arch::is_x86_feature_detected!("sha")
            && std::arch::is_x86_feature_detected!("ssse3")
            && std::arch::is_x86_feature_detected!("sse4.1")
    }
}

/// The compression function on the block at `data[off..off + 64]`, or `None`
/// if this CPU lacks the instructions.
#[inline]
pub fn compress(state: &[u32; 8], data: &[u8], off: usize) -> Option<[u32; 8]> {
    if !available() {
        return None;
    }
    // The same bounds check, so the same panic, as the portable code.
    let block: &[u8; 64] = data[off..off + 64].try_into().unwrap();
    let mut st = *state;
    // SAFETY: `sha`, `ssse3` and `sse4.1` were detected just above.
    unsafe { compress_blocks(&mut st, core::slice::from_ref(block)) };
    Some(st)
}

/// SHA-256 of `X ‖ msg` from the state after the `pre` bytes of `X`, as
/// [`super::sha256_from`] computes it, or `None` if this CPU lacks the
/// instructions. All whole blocks of `msg` go to the kernel in one call.
pub fn sha256_from(state: &[u32; 8], pre: usize, msg: &[u8]) -> Option<[u8; 32]> {
    if !available() {
        return None;
    }
    let mut st = *state;
    let (blocks, tail) = msg.as_chunks::<64>();
    let padding = super::pad(tail, pre + blocks.len() * 64);
    let (final_blocks, rest) = padding.as_chunks::<64>();
    debug_assert!(rest.is_empty());
    // SAFETY: `sha`, `ssse3` and `sse4.1` were detected just above.
    unsafe {
        compress_blocks(&mut st, blocks);
        compress_blocks(&mut st, final_blocks);
    }
    Some(super::digest(&st))
}

/// Four rounds: two SHA256RNDS2, each on two words of `w + k`.
#[inline(always)]
unsafe fn rounds4(abef: &mut __m128i, cdgh: &mut __m128i, w: __m128i, i: usize) {
    let k = _mm_loadu_si128(super::K[4 * i..4 * i + 4].as_ptr() as *const __m128i);
    let wk = _mm_add_epi32(w, k);
    *cdgh = _mm_sha256rnds2_epu32(*cdgh, *abef, wk);
    *abef = _mm_sha256rnds2_epu32(*abef, *cdgh, _mm_shuffle_epi32::<0x0e>(wk));
}

/// The next four schedule words from the previous sixteen.
#[inline(always)]
unsafe fn schedule(w0: __m128i, w1: __m128i, w2: __m128i, w3: __m128i) -> __m128i {
    let t = _mm_add_epi32(_mm_sha256msg1_epu32(w0, w1), _mm_alignr_epi8::<4>(w3, w2));
    _mm_sha256msg2_epu32(t, w3)
}

/// Compress `blocks` into `state` in order.
///
/// # Safety
/// The CPU must have `sha`, `ssse3` and `sse4.1`.
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
unsafe fn compress_blocks(state: &mut [u32; 8], blocks: &[[u8; 64]]) {
    // Byte swap of each 32-bit word: the message words are big-endian.
    let bswap = _mm_set_epi64x(0x0c0d_0e0f_0809_0a0b, 0x0405_0607_0001_0203);
    let dcba = _mm_loadu_si128(state.as_ptr() as *const __m128i);
    let hgfe = _mm_loadu_si128(state[4..].as_ptr() as *const __m128i);
    let cdab = _mm_shuffle_epi32::<0xb1>(dcba);
    let efgh = _mm_shuffle_epi32::<0x1b>(hgfe);
    let mut abef = _mm_alignr_epi8::<8>(cdab, efgh);
    let mut cdgh = _mm_blend_epi16::<0xf0>(efgh, cdab);

    for block in blocks {
        let (abef0, cdgh0) = (abef, cdgh);
        let p = block.as_ptr() as *const __m128i;
        let mut w = [
            _mm_shuffle_epi8(_mm_loadu_si128(p), bswap),
            _mm_shuffle_epi8(_mm_loadu_si128(p.add(1)), bswap),
            _mm_shuffle_epi8(_mm_loadu_si128(p.add(2)), bswap),
            _mm_shuffle_epi8(_mm_loadu_si128(p.add(3)), bswap),
        ];
        let mut i = 0;
        while i < 4 {
            rounds4(&mut abef, &mut cdgh, w[i], i);
            i += 1;
        }
        while i < 16 {
            // w[i % 4] holds words 4(i - 4)..4(i - 4) + 4; it becomes words 4i..4i + 4.
            let next = schedule(w[i % 4], w[(i + 1) % 4], w[(i + 2) % 4], w[(i + 3) % 4]);
            w[i % 4] = next;
            rounds4(&mut abef, &mut cdgh, next, i);
            i += 1;
        }
        abef = _mm_add_epi32(abef, abef0);
        cdgh = _mm_add_epi32(cdgh, cdgh0);
    }

    let feba = _mm_shuffle_epi32::<0x1b>(abef);
    let dchg = _mm_shuffle_epi32::<0xb1>(cdgh);
    let dcba = _mm_blend_epi16::<0xf0>(feba, dchg);
    let hgef = _mm_alignr_epi8::<8>(dchg, feba);
    _mm_storeu_si128(state.as_mut_ptr() as *mut __m128i, dcba);
    _mm_storeu_si128(state[4..].as_mut_ptr() as *mut __m128i, hgef);
}
