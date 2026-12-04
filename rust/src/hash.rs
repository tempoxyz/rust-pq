//! The SLH-DSA hash functions for SHA2 (FIPS 205 §11.2.1 and §11.2.2).
//!
//! `n = 16` (security category 1) uses SHA-256 throughout. `n = 24, 32`
//! (categories 3 and 5) use SHA-512 for `H`, `T_l`, `H_msg` and `PRF_msg`,
//! and SHA-256 for `F` and `PRF`. Every function here is generic in the hash
//! length `N` and branches on it only: `N` is a parameter, never a secret.

use alloc::vec::Vec;
use crate::address::Adrs;
use crate::params::Params;
use crate::sha256::{compress, digest, sha256, sha256_from, H0};
use crate::sha512;
use crate::util::{array_at, byte_at, bytes_at, copy_at, node_at, set_byte, u32_at};

/// `PK.seed` together with the hash states after the first block of every
/// tweakable hash: the SHA-256 state after `PK.seed ‖ toByte(0, 64 − n)`
/// (for `F` and `PRF`, and for every hash when `n = 16`), and for `n > 16`
/// the SHA-512 state after `PK.seed ‖ toByte(0, 128 − n)` (for `H` and
/// `T_l`). Computed once per key generation, signature or verification and
/// shared by all hash calls. For `n = 16` `state512` is unused and zero.
#[derive(Clone, Copy)]
#[allow(clippy::struct_field_names, reason = "`pk_seed` is the FIPS 205 name")]
pub struct Seed<const N: usize> {
    pub pk_seed: [u8; N],
    pub state: [u32; 8],
    pub state512: [u64; 8],
}

/// The `Seed` of `PK.seed`: one compression of `PK.seed ‖ toByte(0, 64 − n)`,
/// and for `n > 16` one SHA-512 compression of `PK.seed ‖ toByte(0, 128 − n)`.
#[must_use]
pub fn seed_ctx<const N: usize>(pk_seed: &[u8; N]) -> Seed<N> {
    let mut blk = [0u8; 64];
    copy_at(&mut blk, 0, pk_seed);
    let state = compress(&H0, &blk, 0);
    let mut state512 = [0u64; 8];
    if N != 16 {
        let mut blk512 = [0u8; 128];
        copy_at(&mut blk512, 0, pk_seed);
        state512 = sha512::compress(&sha512::H0, &blk512, 0);
    }
    Seed { pk_seed: *pk_seed, state, state512 }
}

/// The one padded block that follows `PK.seed ‖ toByte(0, 64 − n)` when
/// hashing `ADRSc ‖ m` with SHA-256 for a short `m` (at most 33 bytes):
/// `ADRSc ‖ m ‖ 0x80 ‖ 0… ‖ bit length`.
#[inline]
#[must_use]
pub fn short_block(adrs: &Adrs, m: &[u8]) -> [u8; 64] {
    let len = m.len();
    let mut blk = [0u8; 64];
    blk[0..22].copy_from_slice(&adrs.compress());
    copy_at(&mut blk, 22, m);
    set_byte(&mut blk, len.saturating_add(22), 0x80);
    let bits = bit_len(len.saturating_add(86));
    blk[62] = bits[0];
    blk[63] = bits[1];
    blk
}

/// The first `n` bytes of the SHA-256 digest for a final state (`n <= 32`).
#[inline]
#[must_use]
pub fn trunc<const N: usize>(st: &[u32; 8]) -> [u8; N] {
    array_at::<N>(&digest(st), 0)
}

/// The first `n` bytes of the SHA-512 digest for a final state.
#[inline]
#[must_use]
pub fn trunc512<const N: usize>(st: &[u64; 8]) -> [u8; N] {
    array_at::<N>(&sha512::digest(st), 0)
}

/// Iterated single-block hashing in place, on several independent blocks.
///
/// Each `blocks[i]` is a `short_block` of an address and an `n`-byte value.
/// Block `i` takes steps `start[i]`, …, `end[i] − 1`: a step writes its
/// number into the last address word (bytes 18..22) and then replaces the
/// value (bytes 22..22 + n) by `Trunc_n` of the SHA-256 compression of the
/// block from `state`. With the seed state that is `F` (or `PRF`) at that
/// address, so a run of steps is Algorithm 5, `chain`. For `n = 16` it is
/// also `H` on a [`pair_block`].
/// The blocks do not depend on each other, which is what the opt-in
/// `hw-sha2` backend uses: it works on four of them at once.
#[cfg(not(all(feature = "platform-sha2", target_arch = "x86_64", target_feature = "sse2")))]
pub fn chain_blocks<const N: usize>(state: &[u32; 8], blocks: &mut [[u8; 64]], start: &[u32], end: &[u32]) {
    #[cfg(all(feature = "hw-sha2", target_arch = "aarch64", target_endian = "little"))]
    {
        if crate::sha256::hw::chain_blocks::<N>(state, blocks, start, end) {
            return;
        }
    }
    chain_blocks_portable::<N>(state, blocks, start, end);
}

/// [`chain_blocks`] in portable code: one block after another, one step
/// after another.
///
/// # Panics
///
/// If `start` or `end` is shorter than `blocks`.
pub fn chain_blocks_portable<const N: usize>(state: &[u32; 8], blocks: &mut [[u8; 64]], start: &[u32], end: &[u32]) {
    assert!(start.len() >= blocks.len() && end.len() >= blocks.len(), "a step range is missing");
    let mut i = 0;
    while i < blocks.len() {
        let mut blk = node_at(blocks, i);
        let mut t = u32_at(start, i);
        let stop = u32_at(end, i);
        while t < stop {
            let tb = t.to_be_bytes();
            blk[18] = tb[0];
            blk[19] = tb[1];
            blk[20] = tb[2];
            blk[21] = tb[3];
            let st = compress(state, &blk, 0);
            copy_at(&mut blk, 22, &trunc::<N>(&st));
            t = t.saturating_add(1);
        }
        if let Some(b) = blocks.get_mut(i) {
            *b = blk;
        }
        i = i.saturating_add(1);
    }
}

/// The `short_block` of `adrs` and `left ‖ right`: the single block of `H`
/// for `n = 16`. (Only called with `N = 16`.)
#[inline]
#[must_use]
pub fn pair_block<const N: usize>(adrs: &Adrs, left: &[u8; N], right: &[u8; N]) -> [u8; 64] {
    let mut blk = [0u8; 64];
    blk[0..22].copy_from_slice(&adrs.compress());
    copy_at(&mut blk, 22, left);
    copy_at(&mut blk, N.saturating_add(22), right);
    set_byte(&mut blk, N.saturating_mul(2).saturating_add(22), 0x80);
    let bits = bit_len(N.saturating_mul(2).saturating_add(86));
    blk[62] = bits[0];
    blk[63] = bits[1];
    blk
}

/// The `n`-byte value held in a block (bytes 22..22 + n).
#[inline]
#[must_use]
pub fn value<const N: usize>(block: &[u8; 64]) -> [u8; N] {
    array_at::<N>(block, 22)
}

/// The big-endian 16-bit encoding of `8 · bytes`, the bit length in the last
/// two bytes of a padded block (`bytes` is below 8192 at every call).
#[inline]
fn bit_len(bytes: usize) -> [u8; 2] {
    u16::try_from(bytes.saturating_mul(8)).expect("a padded message is under 8192 bytes").to_be_bytes()
}

/// `T_len`, the WOTS+ public key compression, on the values held in the
/// chain blocks: `Trunc_n(Hash(PK.seed ‖ toByte(0, b − n) ‖ ADRSc ‖ v_0 ‖ … ‖ v_{len−1}))`
/// where `v_i` is the value of `blocks[i]` (bytes 22..22 + n), `Hash` is
/// SHA-256 with `b = 64` for `n = 16` and SHA-512 with `b = 128` otherwise.
///
/// The message and its padding are built here on the stack: for `n = 16`,
/// 22 + 35·16 = 582 bytes, ten SHA-256 blocks; for `n = 24`, 22 + 51·24 =
/// 1246 bytes, ten SHA-512 blocks; for `n = 32`, 22 + 67·32 = 2166 bytes,
/// eighteen SHA-512 blocks.
#[must_use]
pub fn thash_values<const N: usize>(seed: &Seed<N>, adrs: &Adrs, blocks: &[[u8; 64]]) -> [u8; N] {
    let mlen = N.saturating_mul(blocks.len()).saturating_add(22);
    if N == 16 {
        let mut buf = [0u8; 640];
        buf[0..22].copy_from_slice(&adrs.compress());
        let mut i = 0;
        while i < blocks.len() {
            copy_at(&mut buf, N.saturating_mul(i).saturating_add(22), &value::<N>(&node_at(blocks, i)));
            i = i.saturating_add(1);
        }
        set_byte(&mut buf, mlen, 0x80);
        let total = (mlen.saturating_add(72) / 64).saturating_mul(64);
        let bits = bit_len(mlen.saturating_add(64));
        set_byte(&mut buf, total.saturating_sub(2), bits[0]);
        set_byte(&mut buf, total.saturating_sub(1), bits[1]);
        let mut st = seed.state;
        let mut off = 0;
        while off < total {
            st = compress(&st, &buf, off);
            off = off.saturating_add(64);
        }
        trunc::<N>(&st)
    } else {
        let mut buf = [0u8; 2304];
        buf[0..22].copy_from_slice(&adrs.compress());
        let mut i = 0;
        while i < blocks.len() {
            copy_at(&mut buf, N.saturating_mul(i).saturating_add(22), &value::<N>(&node_at(blocks, i)));
            i = i.saturating_add(1);
        }
        set_byte(&mut buf, mlen, 0x80);
        let total = (mlen.saturating_add(144) / 128).saturating_mul(128);
        let bits = bit_len(mlen.saturating_add(128));
        set_byte(&mut buf, total.saturating_sub(2), bits[0]);
        set_byte(&mut buf, total.saturating_sub(1), bits[1]);
        let mut st = seed.state512;
        let mut off = 0;
        while off < total {
            st = sha512::compress(&st, &buf, off);
            off = off.saturating_add(128);
        }
        trunc512::<N>(&st)
    }
}

/// `Trunc_n(SHA-256(PK.seed ‖ toByte(0, 64 − n) ‖ ADRSc ‖ m))` for a short
/// `m` (at most 33 bytes): `F` and `PRF` (|m| = n), for every parameter set.
///
/// `ADRSc ‖ m` and the SHA-256 padding fit in a single block after the first,
/// so the block is built on the stack and compressed once from the seed state.
#[must_use]
pub fn thash_short<const N: usize>(seed: &Seed<N>, adrs: &Adrs, m: &[u8]) -> [u8; N] {
    let blk = short_block(adrs, m);
    let st = compress(&seed.state, &blk, 0);
    trunc::<N>(&st)
}

/// `H(PK.seed, ADRS, left ‖ right)`: one SHA-256 block from the seed state
/// for `n = 16`; for `n > 16` one SHA-512 block from the SHA-512 seed state,
/// `ADRSc ‖ left ‖ right ‖ 0x80 ‖ 0… ‖ bit length` (22 + 2n + 17 <= 128).
#[must_use]
pub fn thash_pair<const N: usize>(seed: &Seed<N>, adrs: &Adrs, left: &[u8; N], right: &[u8; N]) -> [u8; N] {
    if N == 16 {
        let blk = pair_block::<N>(adrs, left, right);
        let st = compress(&seed.state, &blk, 0);
        trunc::<N>(&st)
    } else {
        let mut blk = [0u8; 128];
        blk[0..22].copy_from_slice(&adrs.compress());
        copy_at(&mut blk, 22, left);
        copy_at(&mut blk, N.saturating_add(22), right);
        set_byte(&mut blk, N.saturating_mul(2).saturating_add(22), 0x80);
        let bits = bit_len(N.saturating_mul(2).saturating_add(150));
        blk[126] = bits[0];
        blk[127] = bits[1];
        let st = sha512::compress(&seed.state512, &blk, 0);
        trunc512::<N>(&st)
    }
}

/// `T_l(PK.seed, ADRS, m)` for any `m` (|m| = l·n), continuing from the
/// precomputed state of the first block: SHA-256 for `n = 16`, SHA-512
/// otherwise.
#[must_use]
pub fn thash<const N: usize>(seed: &Seed<N>, adrs: &Adrs, m: &[u8]) -> [u8; N] {
    let mut buf: Vec<u8> = Vec::new();
    buf.extend_from_slice(&adrs.compress());
    buf.extend_from_slice(m);
    if N == 16 {
        array_at::<N>(&sha256_from(&seed.state, 64, &buf), 0)
    } else {
        array_at::<N>(&sha512::sha512_from(&seed.state512, 128, &buf), 0)
    }
}

/// `PRF_msg(SK.prf, opt_rand, M) = Trunc_n(HMAC-SHA-x(SK.prf, opt_rand ‖ M))`,
/// SHA-256 for `n = 16` and SHA-512 otherwise.
///
/// HMAC hashes `(K ⊕ ipad) ‖ text` and then `(K ⊕ opad) ‖ that digest`. The
/// two key blocks are built here on the stack and compressed first, so
/// `SK.prf` itself is never written to the heap; nor is the inner digest
/// (which depends on `SK.prf`): the outer hash's final block is built on the
/// stack and compressed directly.
#[must_use]
pub fn prf_msg<const N: usize>(sk_prf: &[u8; N], opt_rand: &[u8; N], m: &[u8]) -> [u8; N] {
    let mut buf: Vec<u8> = Vec::new();
    buf.extend_from_slice(opt_rand);
    buf.extend_from_slice(m);
    if N == 16 {
        let mut ipad = [0x36u8; 64];
        let mut opad = [0x5cu8; 64];
        let mut i = 0;
        while i < N {
            let k = byte_at(sk_prf, i);
            set_byte(&mut ipad, i, k ^ 0x36);
            set_byte(&mut opad, i, k ^ 0x5c);
            i = i.saturating_add(1);
        }
        let inner_state = compress(&H0, &ipad, 0);
        let inner = sha256_from(&inner_state, 64, &buf);
        let outer_state = compress(&H0, &opad, 0);
        // The outer hash's only block after the key block, on the stack:
        // `inner ‖ 0x80 ‖ 0… ‖ bit length (64 + 32)·8 = 0x0300`.
        let mut fin = [0u8; 64];
        fin[0..32].copy_from_slice(&inner);
        fin[32] = 0x80;
        fin[62] = 0x03;
        array_at::<N>(&digest(&compress(&outer_state, &fin, 0)), 0)
    } else {
        let mut ipad = [0x36u8; 128];
        let mut opad = [0x5cu8; 128];
        let mut i = 0;
        while i < N {
            let k = byte_at(sk_prf, i);
            set_byte(&mut ipad, i, k ^ 0x36);
            set_byte(&mut opad, i, k ^ 0x5c);
            i = i.saturating_add(1);
        }
        let inner_state = sha512::compress(&sha512::H0, &ipad, 0);
        let inner = sha512::sha512_from(&inner_state, 128, &buf);
        let outer_state = sha512::compress(&sha512::H0, &opad, 0);
        // Likewise: `inner ‖ 0x80 ‖ 0… ‖ bit length (128 + 64)·8 = 0x0600`
        // as a 128-bit integer.
        let mut fin = [0u8; 128];
        fin[0..64].copy_from_slice(&inner);
        fin[64] = 0x80;
        fin[126] = 0x06;
        array_at::<N>(&sha512::digest(&sha512::compress(&outer_state, &fin, 0)), 0)
    }
}

/// `SHA-256(R ‖ PK.seed ‖ PK.root ‖ M)`, the inner hash of `H_msg` for
/// `n = 16`.
///
/// When `M` has at least 16 bytes, the first block is
/// `R ‖ PK.seed ‖ PK.root ‖ M[0..16]` and the rest of `M` is hashed where it
/// lies, so a long message is never copied.
fn h_msg_inner256<const N: usize>(r: &[u8; N], pk_seed: &[u8; N], pk_root: &[u8; N], m: &[u8]) -> [u8; 32] {
    let head = 64usize.saturating_sub(N.saturating_mul(3));
    if m.len() >= head {
        let mut blk = [0u8; 64];
        copy_at(&mut blk, 0, r);
        copy_at(&mut blk, N, pk_seed);
        copy_at(&mut blk, N.saturating_mul(2), pk_root);
        copy_at(&mut blk, N.saturating_mul(3), bytes_at(m, 0, head));
        let st = compress(&H0, &blk, 0);
        sha256_from(&st, 64, bytes_at(m, head, m.len().saturating_sub(head)))
    } else {
        let mut buf: Vec<u8> = Vec::new();
        buf.extend_from_slice(r);
        buf.extend_from_slice(pk_seed);
        buf.extend_from_slice(pk_root);
        buf.extend_from_slice(m);
        sha256(&buf)
    }
}

/// `SHA-512(R ‖ PK.seed ‖ PK.root ‖ M)`, the inner hash of `H_msg` for
/// `n > 16`, likewise: the first block is `R ‖ PK.seed ‖ PK.root` and the
/// first `128 − 3n` bytes of `M`, and the rest of a long `M` is hashed where
/// it lies.
fn h_msg_inner512<const N: usize>(r: &[u8; N], pk_seed: &[u8; N], pk_root: &[u8; N], m: &[u8]) -> [u8; 64] {
    let head = 128usize.saturating_sub(N.saturating_mul(3));
    if m.len() >= head {
        let mut blk = [0u8; 128];
        copy_at(&mut blk, 0, r);
        copy_at(&mut blk, N, pk_seed);
        copy_at(&mut blk, N.saturating_mul(2), pk_root);
        copy_at(&mut blk, N.saturating_mul(3), bytes_at(m, 0, head));
        let st = sha512::compress(&sha512::H0, &blk, 0);
        sha512::sha512_from(&st, 128, bytes_at(m, head, m.len().saturating_sub(head)))
    } else {
        let mut buf: Vec<u8> = Vec::new();
        buf.extend_from_slice(r);
        buf.extend_from_slice(pk_seed);
        buf.extend_from_slice(pk_root);
        buf.extend_from_slice(m);
        sha512::sha512(&buf)
    }
}

/// MGF1 with SHA-256 (RFC 8017 Appendix B.2.1): the first `len` bytes of
/// `SHA-256(seed ‖ 0) ‖ SHA-256(seed ‖ 1) ‖ …` with 4-byte counters.
#[must_use]
pub fn mgf1_sha256(seed: &[u8], len: usize) -> Vec<u8> {
    let mut t: Vec<u8> = Vec::new();
    let mut c: u32 = 0;
    while t.len() < len {
        let mut buf: Vec<u8> = Vec::new();
        buf.extend_from_slice(seed);
        buf.extend_from_slice(&c.to_be_bytes());
        let d = sha256(&buf);
        t.extend_from_slice(&d);
        c = c.saturating_add(1);
    }
    let mut out: Vec<u8> = Vec::new();
    out.extend_from_slice(bytes_at(&t, 0, len));
    out
}

/// MGF1 with SHA-512.
#[must_use]
pub fn mgf1_sha512(seed: &[u8], len: usize) -> Vec<u8> {
    let mut t: Vec<u8> = Vec::new();
    let mut c: u32 = 0;
    while t.len() < len {
        let mut buf: Vec<u8> = Vec::new();
        buf.extend_from_slice(seed);
        buf.extend_from_slice(&c.to_be_bytes());
        let d = sha512::sha512(&buf);
        t.extend_from_slice(&d);
        c = c.saturating_add(1);
    }
    let mut out: Vec<u8> = Vec::new();
    out.extend_from_slice(bytes_at(&t, 0, len));
    out
}

/// `H_msg(R, PK.seed, PK.root, M) =
///  MGF1-SHA-x(R ‖ PK.seed ‖ SHA-x(R ‖ PK.seed ‖ PK.root ‖ M), m)`,
/// with SHA-256 for `n = 16` and SHA-512 otherwise. Returns `m` bytes.
#[must_use]
pub fn h_msg<const N: usize>(p: &Params, r: &[u8; N], pk_seed: &[u8; N], pk_root: &[u8; N], m: &[u8]) -> Vec<u8> {
    let mut seed: Vec<u8> = Vec::new();
    seed.extend_from_slice(r);
    seed.extend_from_slice(pk_seed);
    if N == 16 {
        let inner = h_msg_inner256::<N>(r, pk_seed, pk_root, m);
        seed.extend_from_slice(&inner);
        mgf1_sha256(&seed, p.m)
    } else {
        let inner = h_msg_inner512::<N>(r, pk_seed, pk_root, m);
        seed.extend_from_slice(&inner);
        mgf1_sha512(&seed, p.m)
    }
}

/// Iterated single-block hashing using the x86-64 platform backend.
#[cfg(all(feature = "platform-sha2", target_arch = "x86_64", target_feature = "sse2"))]
pub use crate::sha256::x86::chain_blocks;
