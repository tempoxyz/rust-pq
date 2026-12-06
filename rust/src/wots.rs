//! WOTS+ one-time signatures (FIPS 205 §5).
//!
//! The chains of a key are `len = 2n + 3` blocks of [`chain_blocks`]; the
//! block arrays have room for the largest `len` (67, for n = 32) and the
//! first `len` are used.

use alloc::vec::Vec;
use crate::address::{Adrs, WOTS_PK, WOTS_PRF};
use crate::hash::{chain_blocks, short_block, thash_values, Seed};
use crate::params::{LEN2, LEN_MAX, LG_W, W};
use crate::util::{base_2b, block};

/// The `len` base-w digits signed by WOTS+: the message digits followed by
/// the checksum digits (Algorithm 7, lines 1–7).
#[must_use]
/// # Panics
///
/// Panics if the base-w digits or checksum overflow `u32` (unreachable for `W = 16`).
pub fn wots_digits<const N: usize>(m: &[u8; N]) -> Vec<u32> {
    let len1 = 2 * N;
    let mut msg = base_2b(m, LG_W, len1);
    let mut csum: u32 = 0;
    let mut i = 0;
    while i < len1 {
        csum = csum.checked_add((W - 1).checked_sub(*msg.get(i).expect("i < len1 == msg.len()")).expect("base-w digits are below W")).expect("WOTS+ checksum fits in u32");
        i += 1;
    }
    csum <<= 4;
    let [_, _, c_hi, c_lo] = csum.to_be_bytes();
    let cb = [c_hi, c_lo];
    let tail = base_2b(&cb, LG_W, LEN2);
    msg.extend_from_slice(&tail);
    msg
}

/// The blocks of the `len` chains of a WOTS+ key, each holding its secret
/// value: `PRF` at every chain address, computed in place as one step of
/// [`chain_blocks`] on the `PRF` blocks. A `PRF` block and the chain block
/// for the same chain differ only in the address type (byte 9), which is
/// then switched.
///
/// # Panics
///
/// Panics if internal WOTS chain index overflows `u32` (unreachable for FIPS 205).
fn sk_blocks<const N: usize>(sk_seed: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> [[u8; 64]; LEN_MAX] {
    let len = 2 * N + LEN2;
    let sk_adrs = adrs.with_type(WOTS_PRF).with_keypair(adrs.keypair);
    let mut blocks = [[0u8; 64]; LEN_MAX];
    let mut i = 0;
    while i < len {
        *blocks.get_mut(i).expect("i < len <= LEN_MAX") = short_block(&sk_adrs.with_word2(u32::try_from(i).expect("a WOTS+ key has at most 67 chains")), sk_seed);
        i += 1;
    }
    chain_blocks::<N>(&seed.state, blocks.get_mut(0..len).expect("len <= LEN_MAX"), &[0u32; LEN_MAX], &[1u32; LEN_MAX]);
    let [_, _, _, typ] = adrs.typ.to_be_bytes();
    let mut i = 0;
    while i < len {
        blocks.get_mut(i).expect("i < len <= LEN_MAX")[9] = typ;
        i += 1;
    }
    blocks
}

/// Algorithm 6, `wots_pkGen`.
///
/// # Panics
///
/// Only if `2 * N + LEN2 > LEN_MAX` (outside FIPS 205, where `N <= 32`).
#[must_use]
pub fn wots_pk_gen<const N: usize>(sk_seed: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
    #[cfg(feature = "simd")]
    if let Some(pk) = crate::backend::sha2_wots_pk_gen(sk_seed, seed, adrs) {
        return pk;
    }
    let len = 2 * N + LEN2;
    let mut blocks = sk_blocks::<N>(sk_seed, seed, adrs);
    chain_blocks::<N>(&seed.state, blocks.get_mut(0..len).expect("len <= LEN_MAX"), &[0u32; LEN_MAX], &[W - 1; LEN_MAX]);
    let pk_adrs = adrs.with_type(WOTS_PK).with_keypair(adrs.keypair);
    thash_values::<N>(seed, &pk_adrs, blocks.get(0..len).expect("len <= LEN_MAX"))
}

/// Algorithm 7, `wots_sign`.
///
/// # Panics
///
/// Only if `2 * N + LEN2 > LEN_MAX` (outside FIPS 205, where `N <= 32`).
#[must_use]
pub fn wots_sign<const N: usize>(m: &[u8; N], sk_seed: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> Vec<u8> {
    #[cfg(feature = "simd")]
    if let Some(sig) = crate::backend::sha2_wots_sign(m, sk_seed, seed, adrs) {
        return sig;
    }
    let len = 2 * N + LEN2;
    let msg = wots_digits::<N>(m);
    let mut blocks = sk_blocks::<N>(sk_seed, seed, adrs);
    chain_blocks::<N>(&seed.state, blocks.get_mut(0..len).expect("len <= LEN_MAX"), &[0u32; LEN_MAX], &msg);
    let mut sig: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < len {
        push_chain_value::<N>(&mut sig, &blocks, i);
        i += 1;
    }
    sig
}

// The chain value in block `i` (its `n` bytes from byte 22), appended to
// `sig`. (A helper: Aeneas fails on `get` matched inside the loop.)
/// # Panics
///
/// Panics if `i >= blocks.len()` or `22 + N > 64`.
fn push_chain_value<const N: usize>(sig: &mut Vec<u8>, blocks: &[[u8; 64]], i: usize) {
    sig.extend_from_slice(blocks.get(i).expect("i < len <= LEN_MAX").get(22..22 + N).expect("22 + N <= 64"));
}

/// Algorithm 8, `wots_pkFromSig`. `sig` holds `len` blocks of `n` bytes.
///
/// # Panics
///
/// If `2 * N + LEN2 > LEN_MAX` or `sig` has fewer than `(2 * N + LEN2) * N`
/// bytes. The Lean proofs show both bounds hold for every FIPS 205 parameter set.
#[must_use]
pub fn wots_pk_from_sig<const N: usize>(sig: &[u8], m: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
    #[cfg(feature = "simd")]
    if let Some(pk) = crate::backend::sha2_wots_recover_arm(sig, m, seed, adrs) {
        return pk;
    }
    let len = 2 * N + LEN2;
    let msg = wots_digits::<N>(m);
    #[cfg(feature = "simd")]
    if let Some(pk) = crate::backend::sha2_wots_recover_x86(seed, adrs, sig, &msg) {
        return pk;
    }
    let mut blocks = [[0u8; 64]; LEN_MAX];
    let mut i = 0;
    while i < len {
        *blocks.get_mut(i).expect("i < len <= LEN_MAX") = short_block(&adrs.with_word2(u32::try_from(i).expect("a WOTS+ key has at most 67 chains")), &block::<N>(sig, i));
        i += 1;
    }
    chain_blocks::<N>(&seed.state, blocks.get_mut(0..len).expect("len <= LEN_MAX"), &msg, &[W - 1; LEN_MAX]);
    let pk_adrs = adrs.with_type(WOTS_PK).with_keypair(adrs.keypair);
    thash_values::<N>(seed, &pk_adrs, blocks.get(0..len).expect("len <= LEN_MAX"))
}

#[cfg(all(feature = "simd", target_arch = "x86_64", target_feature = "sse2"))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
pub(crate) mod wide;

#[cfg(all(feature = "simd", target_arch = "aarch64", target_endian = "little"))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
pub(crate) mod arm;
