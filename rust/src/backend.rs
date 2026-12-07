//! Centralized architecture and runtime-feature dispatch for `simd` kernels.
//!
//! Keeps target-architecture `#[cfg]` selection and CPU feature probes in one
//! module so algorithm modules (`sha256`, `sha512`, `hash`, `wots`, `fors`,
//! `xmss`, `shake256`, and `shake`) stay focused on FIPS 205 logic.

use alloc::vec::Vec;
use crate::address::Adrs;
use crate::hash::Seed as Sha2Seed;
use crate::params::Params;
use crate::shake::hash::Seed as ShakeSeed;

/// SHA-256 single-block compression dispatched to the active platform backend.
#[inline]
pub(crate) fn sha256_compress(state: &[u32; 8], data: &[u8], off: usize) -> [u32; 8] {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        #[cfg(feature = "fuzz-dispatch")]
        if !crate::caps::allow(crate::caps::BackendCaps::X86_SCALAR_STREAM) {
            return crate::sha256::compress_portable(state, data, off);
        }
        assert!(off <= data.len() && data.len() - off >= 64, "the block runs past the end of the data");
        let block: &[u8; 64] = data[off..off + 64].try_into().unwrap();
        let mut out = *state;
        crate::sha256::stream::remainder(&mut out, core::slice::from_ref(block));
        out
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
    {
        #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
        if let Some(out) = crate::sha256::hw::compress(state, data, off) {
            return out;
        }
        crate::sha256::compress_portable(state, data, off)
    }
}

/// Compress complete 64-byte SHA-256 message blocks using the active backend.
#[inline]
pub(crate) fn sha256_compress_blocks(state: &mut [u32; 8], blocks: &[[u8; 64]]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        #[cfg(feature = "fuzz-dispatch")]
        if !crate::caps::allow(crate::caps::BackendCaps::X86_SCALAR_STREAM) {
            for block in blocks {
                *state = crate::sha256::compress_portable(state, block, 0);
            }
            return;
        }
        let rest = crate::sha256::stream::prefix(state, blocks);
        crate::sha256::stream::remainder(state, rest);
    }
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        #[cfg(feature = "fuzz-dispatch")]
        if !crate::caps::allow(crate::caps::BackendCaps::ARM_PLATFORM_SHA2) {
            for block in blocks {
                *state = sha256_compress(state, block, 0);
            }
            return;
        }
        sha2_platform::block_api::compress256(state, blocks);
    }
    #[cfg(not(any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little"))))]
    {
        for block in blocks {
            *state = sha256_compress(state, block, 0);
        }
    }
}

/// Compress the 1-2 padded final SHA-256 blocks using the active backend.
#[inline]
pub(crate) fn sha256_compress_final(state: &mut [u32; 8], blocks: &[[u8; 64]]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        #[cfg(feature = "fuzz-dispatch")]
        if !crate::caps::allow(crate::caps::BackendCaps::X86_SCALAR_STREAM) {
            for block in blocks {
                *state = crate::sha256::compress_portable(state, block, 0);
            }
            return;
        }
        crate::sha256::stream::remainder(state, blocks);
    }
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        #[cfg(feature = "fuzz-dispatch")]
        if !crate::caps::allow(crate::caps::BackendCaps::ARM_PLATFORM_SHA2) {
            for block in blocks {
                *state = sha256_compress(state, block, 0);
            }
            return;
        }
        sha2_platform::block_api::compress256(state, blocks);
    }
    #[cfg(not(any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little"))))]
    {
        for block in blocks {
            *state = sha256_compress(state, block, 0);
        }
    }
}

/// SHA-512 single-block compression dispatched to the active platform backend.
#[inline]
pub(crate) fn sha512_compress(state: &[u64; 8], data: &[u8], off: usize) -> [u64; 8] {
    #[cfg(any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little", not(target_vendor = "apple"))))]
    {
        #[cfg(all(feature = "fuzz-dispatch", target_arch = "x86_64"))]
        if !crate::caps::allow(crate::caps::BackendCaps::X86_SCALAR_STREAM) {
            return crate::sha512::compress_portable(state, data, off);
        }
        #[cfg(all(feature = "fuzz-dispatch", not(target_arch = "x86_64")))]
        if !crate::caps::allow(crate::caps::BackendCaps::ARM_PLATFORM_SHA2) {
            if let Some(out) = crate::sha512::hw::compress(state, data, off) {
                return out;
            }
            return crate::sha512::compress_portable(state, data, off);
        }
        assert!(off <= data.len() && data.len() - off >= 128, "the block runs past the end of the data");
        let block: &[u8; 128] = data[off..off + 128].try_into().unwrap();
        let mut out = *state;
        #[cfg(target_arch = "x86_64")]
        crate::sha512::stream::remainder(&mut out, core::slice::from_ref(block));
        #[cfg(not(target_arch = "x86_64"))]
        sha2_platform::block_api::compress512(&mut out, core::slice::from_ref(block));
        out
    }
    #[cfg(not(any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little", not(target_vendor = "apple")))))]
    {
        #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
        if let Some(out) = crate::sha512::hw::compress(state, data, off) {
            return out;
        }
        crate::sha512::compress_portable(state, data, off)
    }
}

/// Compress complete 128-byte SHA-512 message blocks using the active backend.
#[inline]
pub(crate) fn sha512_compress_blocks(state: &mut [u64; 8], blocks: &[[u8; 128]]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        #[cfg(feature = "fuzz-dispatch")]
        if !crate::caps::allow(crate::caps::BackendCaps::X86_SCALAR_STREAM) {
            for block in blocks {
                *state = crate::sha512::compress_portable(state, block, 0);
            }
            return;
        }
        let rest = crate::sha512::stream::prefix(state, blocks);
        crate::sha512::stream::remainder(state, rest);
    }
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        #[cfg(feature = "fuzz-dispatch")]
        if !crate::caps::allow(crate::caps::BackendCaps::ARM_PLATFORM_SHA2) {
            for block in blocks {
                *state = sha512_compress(state, block, 0);
            }
            return;
        }
        sha2_platform::block_api::compress512(state, blocks);
    }
    #[cfg(not(any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little"))))]
    {
        for block in blocks {
            *state = sha512_compress(state, block, 0);
        }
    }
}

/// Compress the 1-2 padded final SHA-512 blocks using the active backend.
#[inline]
pub(crate) fn sha512_compress_final(state: &mut [u64; 8], blocks: &[[u8; 128]]) {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        #[cfg(feature = "fuzz-dispatch")]
        if !crate::caps::allow(crate::caps::BackendCaps::X86_SCALAR_STREAM) {
            for block in blocks {
                *state = crate::sha512::compress_portable(state, block, 0);
            }
            return;
        }
        crate::sha512::stream::remainder(state, blocks);
    }
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        #[cfg(feature = "fuzz-dispatch")]
        if !crate::caps::allow(crate::caps::BackendCaps::ARM_PLATFORM_SHA2) {
            for block in blocks {
                *state = sha512_compress(state, block, 0);
            }
            return;
        }
        sha2_platform::block_api::compress512(state, blocks);
    }
    #[cfg(not(any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little"))))]
    {
        for block in blocks {
            *state = sha512_compress(state, block, 0);
        }
    }
}

/// Batched SHA-512 Merkle parent hashing; returns the number of parents computed.
#[inline]
pub(crate) fn sha512_parents<const N: usize>(
    state512: &[u64; 8],
    adrs: Adrs,
    start_idx: u32,
    vals: &mut [[u8; N]],
    cnt: usize,
) -> usize {
    #[cfg(any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little")))]
    {
        crate::sha512::parents::parents(state512, adrs, start_idx, vals, cnt)
    }
    #[cfg(not(any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little"))))]
    {
        let _ = (state512, adrs, start_idx, vals, cnt);
        0
    }
}

/// Batched SHA-512 FORS authentication-path climbing; returns the number of trees processed.
#[inline]
pub(crate) fn sha512_path_parents<const N: usize>(
    state512: &[u64; 8],
    adrs: Adrs,
    vals: &mut [[u8; N]],
    idx: &mut [u32],
    sig: &[u8],
    a: usize,
    h: usize,
) -> usize {
    #[cfg(any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little")))]
    {
        crate::sha512::parents::path_parents(state512, adrs, vals, idx, sig, a, h)
    }
    #[cfg(not(any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little"))))]
    {
        let _ = (state512, adrs, vals, idx, sig, a, h);
        0
    }
}

/// Iterated single-block SHA-256 chain hashing dispatched to the active platform backend.
#[inline]
pub(crate) fn chain_blocks<const N: usize>(
    state: &[u32; 8],
    blocks: &mut [[u8; 64]],
    start: &[u32],
    end: &[u32],
) {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        crate::sha256::x86::chain_blocks::<N>(state, blocks, start, end);
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
    {
        #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
        if crate::sha256::hw::chain_blocks::<N>(state, blocks, start, end) {
            return;
        }
        crate::hash::chain_blocks_portable::<N>(state, blocks, start, end);
    }
}

#[inline]
pub(crate) fn sha2_wots_pk_gen<const N: usize>(
    sk_seed: &[u8; N],
    seed: &Sha2Seed<N>,
    adrs: Adrs,
) -> Option<[u8; N]> {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    if matches!(N, 16 | 24 | 32) && crate::sha256::arm_wide::available() {
        return Some(crate::wots::arm::pk_gen(sk_seed, seed, adrs));
    }
    let _ = (sk_seed, seed, adrs);
    None
}

#[inline]
pub(crate) fn sha2_wots_sign<const N: usize>(
    m: &[u8; N],
    sk_seed: &[u8; N],
    seed: &Sha2Seed<N>,
    adrs: Adrs,
) -> Option<Vec<u8>> {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    if matches!(N, 16 | 24 | 32) && crate::sha256::arm_wide::available() {
        return Some(crate::wots::arm::sign(m, sk_seed, seed, adrs));
    }
    let _ = (m, sk_seed, seed, adrs);
    None
}

#[inline]
pub(crate) fn sha2_wots_recover_arm<const N: usize>(
    sig: &[u8],
    m: &[u8; N],
    seed: &Sha2Seed<N>,
    adrs: Adrs,
) -> Option<[u8; N]> {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    if matches!(N, 16 | 24 | 32) && crate::sha256::arm_wide::available() {
        return Some(crate::wots::arm::recover(sig, m, seed, adrs));
    }
    let _ = (sig, m, seed, adrs);
    None
}

#[inline]
pub(crate) fn sha2_wots_recover_x86<const N: usize>(
    seed: &Sha2Seed<N>,
    adrs: Adrs,
    sig: &[u8],
    digits: &[u32],
) -> Option<[u8; N]> {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    if matches!(N, 16 | 24 | 32) && crate::sha256::x86::avx512_available() {
        return Some(crate::wots::wide::recover(seed, adrs, sig, digits));
    }
    let _ = (seed, adrs, sig, digits);
    None
}

#[inline]
pub(crate) fn sha2_xmss_node<const N: usize>(
    sk_seed: &[u8; N],
    i: u32,
    z: u32,
    seed: &Sha2Seed<N>,
    adrs: Adrs,
) -> Option<[u8; N]> {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    if matches!(N, 16 | 24 | 32) && (2..=4).contains(&z) && crate::sha256::x86::avx512_available() {
        return Some(crate::xmss::wide::batch_root(sk_seed, i, z, seed, adrs));
    }
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    if matches!(N, 16 | 24 | 32) && (1..=4).contains(&z) && crate::sha256::arm_wide::available() {
        return Some(crate::xmss::arm::batch_root(sk_seed, i, z, seed, adrs));
    }
    let _ = (sk_seed, i, z, seed, adrs);
    None
}

#[inline]
pub(crate) fn sha2_fors_batch<const N: usize>(
    sk_seed: &[u8; N],
    i: u32,
    z: u32,
    seed: &Sha2Seed<N>,
    adrs: Adrs,
) -> Option<[u8; N]> {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    if z >= 3 && matches!(N, 16 | 24 | 32) && crate::sha256::x86::avx512_available() {
        return Some(crate::fors::wide::subtree(sk_seed, i, z, seed, adrs));
    }
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    if matches!(N, 16 | 24 | 32) && crate::sha256::arm_wide::available() {
        return Some(crate::fors::arm::subtree(sk_seed, i, z, seed, adrs));
    }
    let _ = (sk_seed, i, z, seed, adrs);
    None
}

#[inline]
pub(crate) fn sha2_fors_pk_from_sig<const N: usize>(
    p: &Params,
    sig: &[u8],
    md: &[u8],
    seed: &Sha2Seed<N>,
    adrs: Adrs,
) -> Option<[u8; N]> {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    if matches!(N, 16 | 24 | 32) && crate::sha256::arm_wide::available() {
        return Some(crate::fors::arm::pk_from_sig(p, sig, md, seed, adrs));
    }
    let _ = (p, sig, md, seed, adrs);
    None
}

/// Accelerated single-state Keccak-f[1600]; returns `true` when handled.
#[inline]
pub(crate) fn shake_permute(state: &mut [u64; 25]) -> bool {
    #[cfg(all(feature = "parallel", target_arch = "x86_64", target_feature = "sse2"))]
    if crate::sha256::x86::avx512_available() {
        // Absorbing an all-zero rate block applies exactly one Keccak permutation.
        crate::shake256::stream_x86::blocks(state, &[0; 136]);
        return true;
    }
    #[cfg(all(target_arch = "aarch64", target_endian = "little", target_vendor = "apple"))]
    if crate::sha512::hw::arm::available() {
        crate::shake256::parallel::single(state);
        return true;
    }
    #[cfg(all(target_arch = "aarch64", target_endian = "little", not(target_vendor = "apple")))]
    {
        #[cfg(feature = "fuzz-dispatch")]
        if !crate::caps::allow(crate::caps::BackendCaps::ARM_ORIENTED_KECCAK) {
            return false;
        }
        crate::shake256::oriented::permute(state);
        return true;
    }
    #[allow(unreachable_code)]
    {
        let _ = state;
        false
    }
}

/// Accelerated multi-block SHAKE256 absorption; returns `true` when `blocks` was absorbed.
#[inline]
pub(crate) fn shake_absorb_blocks(lanes: &mut [u64; 25], blocks: &[u8]) -> bool {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    if crate::sha256::x86::avx512_available() {
        crate::shake256::stream_x86::blocks(lanes, blocks);
        return true;
    }
    #[cfg(all(target_arch = "aarch64", target_endian = "little", target_vendor = "apple"))]
    if crate::sha512::hw::arm::available() {
        crate::shake256::parallel::blocks(lanes, blocks);
        return true;
    }
    #[cfg(all(target_arch = "aarch64", target_endian = "little", not(target_vendor = "apple")))]
    {
        #[cfg(feature = "fuzz-dispatch")]
        if !crate::caps::allow(crate::caps::BackendCaps::ARM_ORIENTED_KECCAK) {
            return false;
        }
        crate::shake256::oriented::blocks(lanes, blocks);
        return true;
    }
    #[allow(unreachable_code)]
    {
        let _ = (lanes, blocks);
        false
    }
}

/// Whether multi-block SHAKE256 streaming kernels exist on this target.
#[inline(always)]
pub(crate) const fn shake_has_block_kernel() -> bool {
    cfg!(any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little")))
}

#[inline]
pub(crate) fn shake_wots_pk_gen<const N: usize>(
    sk: &[u8; N],
    seed: &ShakeSeed<N>,
    adrs: Adrs,
) -> Option<[u8; N]> {
    #[cfg(any(all(target_arch = "aarch64", target_endian = "little"), all(target_arch = "x86_64", target_feature = "sse2")))]
    if crate::shake::batch::available::<N>() {
        return Some(crate::shake::batch::keygen(sk, seed, adrs));
    }
    let _ = (sk, seed, adrs);
    None
}

#[inline]
pub(crate) fn shake_wots_sign<const N: usize>(
    sk: &[u8; N],
    seed: &ShakeSeed<N>,
    adrs: Adrs,
    digits: &[u32],
) -> Option<Vec<u8>> {
    #[cfg(any(all(target_arch = "aarch64", target_endian = "little"), all(target_arch = "x86_64", target_feature = "sse2")))]
    if crate::shake::batch::available::<N>() {
        return Some(crate::shake::batch::sign(sk, seed, adrs, digits));
    }
    let _ = (sk, seed, adrs, digits);
    None
}

#[inline]
pub(crate) fn shake_wots_pk_from_sig<const N: usize>(
    sig: &[u8],
    seed: &ShakeSeed<N>,
    adrs: Adrs,
    digits: &[u32],
) -> Option<[u8; N]> {
    #[cfg(any(all(target_arch = "aarch64", target_endian = "little"), all(target_arch = "x86_64", target_feature = "sse2")))]
    if crate::shake::batch::available::<N>() {
        return Some(crate::shake::batch::recover(sig, seed, adrs, digits));
    }
    let _ = (sig, seed, adrs, digits);
    None
}

#[inline]
pub(crate) fn shake_fors_node<const N: usize>(
    sk: &[u8; N],
    i: u32,
    z: u32,
    seed: &ShakeSeed<N>,
    adrs: Adrs,
) -> Option<[u8; N]> {
    #[cfg(any(all(target_arch = "aarch64", target_endian = "little"), all(target_arch = "x86_64", target_feature = "sse2")))]
    if z >= 3 && crate::shake256::parallel::WIDTH == 8 && crate::shake::batch::available::<N>() {
        return Some(crate::shake::fors_batch::fors_subtree_horiz(sk, seed, adrs, i, z));
    }
    let _ = (sk, i, z, seed, adrs);
    None
}

#[inline]
pub(crate) fn shake_fors_sign<const N: usize>(
    p: &Params,
    indices: &[u32],
    sk_seed: &[u8; N],
    seed: &ShakeSeed<N>,
    adrs: Adrs,
) -> Option<Vec<u8>> {
    #[cfg(any(all(target_arch = "aarch64", target_endian = "little"), all(target_arch = "x86_64", target_feature = "sse2")))]
    if crate::shake::batch::available::<N>() {
        return Some(crate::shake::fors_batch::sign(p, indices, sk_seed, seed, adrs));
    }
    let _ = (p, indices, sk_seed, seed, adrs);
    None
}

#[inline]
pub(crate) fn shake_fors_pk_from_sig<const N: usize>(
    p: &Params,
    indices: &[u32],
    sig: &[u8],
    seed: &ShakeSeed<N>,
    adrs: Adrs,
) -> Option<[u8; N]> {
    #[cfg(any(all(target_arch = "aarch64", target_endian = "little"), all(target_arch = "x86_64", target_feature = "sse2")))]
    if crate::shake::batch::available::<N>() {
        return Some(crate::shake::fors_batch::recover(p, indices, sig, seed, adrs));
    }
    let _ = (p, indices, sig, seed, adrs);
    None
}

#[inline]
pub(crate) fn shake_xmss_node<const N: usize>(
    sk_seed: &[u8; N],
    seed: &ShakeSeed<N>,
    i: u32,
    z: u32,
    adrs: Adrs,
) -> Option<[u8; N]> {
    #[cfg(any(all(target_arch = "aarch64", target_endian = "little"), all(target_arch = "x86_64", target_feature = "sse2")))]
    if z >= 1 && crate::shake::batch::available::<N>() {
        return Some(crate::shake::batch::xmss_subtree(sk_seed, seed, i, z, adrs));
    }
    let _ = (sk_seed, seed, i, z, adrs);
    None
}

#[inline]
pub(crate) fn shake_xmss_sign<const N: usize>(
    p: &Params,
    m: &[u8; N],
    sk_seed: &[u8; N],
    idx: u32,
    seed: &ShakeSeed<N>,
    adrs: Adrs,
) -> Option<Vec<u8>> {
    #[cfg(any(all(target_arch = "aarch64", target_endian = "little"), all(target_arch = "x86_64", target_feature = "sse2")))]
    if p.hp >= 3 && crate::shake::batch::available::<N>() {
        return Some(crate::shake::batch::xmss_sign_batch(p, m, sk_seed, idx, seed, adrs));
    }
    let _ = (p, m, sk_seed, idx, seed, adrs);
    None
}
