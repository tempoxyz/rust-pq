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

/// `PK.seed` together with the hash states after the first block of every
/// tweakable hash: the SHA-256 state after `PK.seed ‖ toByte(0, 64 − n)`
/// (for `F` and `PRF`, and for every hash when `n = 16`), and for `n > 16`
/// the SHA-512 state after `PK.seed ‖ toByte(0, 128 − n)` (for `H` and
/// `T_l`). Computed once per key generation, signature or verification and
/// shared by all hash calls. For `n = 16` `state512` is unused and zero.
#[derive(Clone, Copy)]
pub struct Seed<const N: usize> {
    pub pk_seed: [u8; N],
    pub state: [u32; 8],
    pub state512: [u64; 8],
}

/// The `Seed` of `PK.seed`: one compression of `PK.seed ‖ toByte(0, 64 − n)`,
/// and for `n > 16` one SHA-512 compression of `PK.seed ‖ toByte(0, 128 − n)`.
pub fn seed_ctx<const N: usize>(pk_seed: &[u8; N]) -> Seed<N> {
    let mut blk = [0u8; 64];
    blk[0..N].copy_from_slice(pk_seed);
    let state = compress(&H0, &blk, 0);
    let mut state512 = [0u64; 8];
    if N != 16 {
        let mut blk512 = [0u8; 128];
        blk512[0..N].copy_from_slice(pk_seed);
        state512 = sha512::compress(&sha512::H0, &blk512, 0);
    }
    Seed { pk_seed: *pk_seed, state, state512 }
}

/// The one padded block that follows `PK.seed ‖ toByte(0, 64 − n)` when
/// hashing `ADRSc ‖ m` with SHA-256 for a short `m` (at most 33 bytes):
/// `ADRSc ‖ m ‖ 0x80 ‖ 0… ‖ bit length`.
#[inline(always)]
pub fn short_block(adrs: &Adrs, m: &[u8]) -> [u8; 64] {
    let len = m.len();
    let mut blk = [0u8; 64];
    blk[0..22].copy_from_slice(&adrs.compress());
    blk[22..22 + len].copy_from_slice(m);
    blk[22 + len] = 0x80;
    let bits = (86 + len) * 8;
    blk[62] = (bits >> 8) as u8;
    blk[63] = bits as u8;
    blk
}

/// The first `n` bytes of the SHA-256 digest for a final state (`n <= 32`).
#[inline(always)]
pub fn trunc<const N: usize>(st: &[u32; 8]) -> [u8; N] {
    let d = digest(st);
    let mut out = [0u8; N];
    out.copy_from_slice(&d[0..N]);
    out
}

/// The first `n` bytes of the SHA-512 digest for a final state.
#[inline(always)]
pub fn trunc512<const N: usize>(st: &[u64; 8]) -> [u8; N] {
    let d = sha512::digest(st);
    let mut out = [0u8; N];
    out.copy_from_slice(&d[0..N]);
    out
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
    chain_blocks_portable::<N>(state, blocks, start, end)
}

/// [`chain_blocks`] in portable code: one block after another, one step
/// after another.
pub fn chain_blocks_portable<const N: usize>(state: &[u32; 8], blocks: &mut [[u8; 64]], start: &[u32], end: &[u32]) {
    let mut i = 0;
    while i < blocks.len() {
        let mut t = start[i];
        while t < end[i] {
            blocks[i][18] = (t >> 24) as u8;
            blocks[i][19] = (t >> 16) as u8;
            blocks[i][20] = (t >> 8) as u8;
            blocks[i][21] = t as u8;
            let st = compress(state, &blocks[i], 0);
            let d = trunc::<N>(&st);
            blocks[i][22..22 + N].copy_from_slice(&d);
            t += 1;
        }
        i += 1;
    }
}

/// The `short_block` of `adrs` and `left ‖ right`: the single block of `H`
/// for `n = 16`. (Only called with `N = 16`.)
#[inline(always)]
pub fn pair_block<const N: usize>(adrs: &Adrs, left: &[u8; N], right: &[u8; N]) -> [u8; 64] {
    let mut blk = [0u8; 64];
    blk[0..22].copy_from_slice(&adrs.compress());
    blk[22..22 + N].copy_from_slice(left);
    blk[22 + N..22 + 2 * N].copy_from_slice(right);
    blk[22 + 2 * N] = 0x80;
    let bits = (86 + 2 * N) * 8;
    blk[62] = (bits >> 8) as u8;
    blk[63] = bits as u8;
    blk
}

/// The `n`-byte value held in a block (bytes 22..22 + n).
#[inline(always)]
pub fn value<const N: usize>(block: &[u8; 64]) -> [u8; N] {
    let mut out = [0u8; N];
    out.copy_from_slice(&block[22..22 + N]);
    out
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
pub fn thash_values<const N: usize>(seed: &Seed<N>, adrs: &Adrs, blocks: &[[u8; 64]]) -> [u8; N] {
    let mlen = 22 + N * blocks.len();
    if N == 16 {
        let mut buf = [0u8; 640];
        buf[0..22].copy_from_slice(&adrs.compress());
        let mut i = 0;
        while i < blocks.len() {
            buf[22 + N * i..22 + N * i + N].copy_from_slice(&blocks[i][22..22 + N]);
            i += 1;
        }
        buf[mlen] = 0x80;
        let total = (mlen + 9 + 63) / 64 * 64;
        let bits = (64 + mlen) * 8;
        buf[total - 2] = (bits >> 8) as u8;
        buf[total - 1] = bits as u8;
        let mut st = seed.state;
        let mut off = 0;
        while off < total {
            st = compress(&st, &buf, off);
            off += 64;
        }
        trunc::<N>(&st)
    } else {
        let mut buf = [0u8; 2304];
        buf[0..22].copy_from_slice(&adrs.compress());
        let mut i = 0;
        while i < blocks.len() {
            buf[22 + N * i..22 + N * i + N].copy_from_slice(&blocks[i][22..22 + N]);
            i += 1;
        }
        buf[mlen] = 0x80;
        let total = (mlen + 17 + 127) / 128 * 128;
        let bits = (128 + mlen) * 8;
        buf[total - 2] = (bits >> 8) as u8;
        buf[total - 1] = bits as u8;
        let mut st = seed.state512;
        let mut off = 0;
        while off < total {
            st = sha512::compress(&st, &buf, off);
            off += 128;
        }
        trunc512::<N>(&st)
    }
}

/// `Trunc_n(SHA-256(PK.seed ‖ toByte(0, 64 − n) ‖ ADRSc ‖ m))` for a short
/// `m` (at most 33 bytes): `F` and `PRF` (|m| = n), for every parameter set.
///
/// `ADRSc ‖ m` and the SHA-256 padding fit in a single block after the first,
/// so the block is built on the stack and compressed once from the seed state.
pub fn thash_short<const N: usize>(seed: &Seed<N>, adrs: &Adrs, m: &[u8]) -> [u8; N] {
    let blk = short_block(adrs, m);
    let st = compress(&seed.state, &blk, 0);
    trunc::<N>(&st)
}

/// `H(PK.seed, ADRS, left ‖ right)`: one SHA-256 block from the seed state
/// for `n = 16`; for `n > 16` one SHA-512 block from the SHA-512 seed state,
/// `ADRSc ‖ left ‖ right ‖ 0x80 ‖ 0… ‖ bit length` (22 + 2n + 17 <= 128).
pub fn thash_pair<const N: usize>(seed: &Seed<N>, adrs: &Adrs, left: &[u8; N], right: &[u8; N]) -> [u8; N] {
    if N == 16 {
        let blk = pair_block::<N>(adrs, left, right);
        let st = compress(&seed.state, &blk, 0);
        trunc::<N>(&st)
    } else {
        let mut blk = [0u8; 128];
        blk[0..22].copy_from_slice(&adrs.compress());
        blk[22..22 + N].copy_from_slice(left);
        blk[22 + N..22 + 2 * N].copy_from_slice(right);
        blk[22 + 2 * N] = 0x80;
        let bits = (150 + 2 * N) * 8;
        blk[126] = (bits >> 8) as u8;
        blk[127] = bits as u8;
        let st = sha512::compress(&seed.state512, &blk, 0);
        trunc512::<N>(&st)
    }
}

/// `T_l(PK.seed, ADRS, m)` for any `m` (|m| = l·n), continuing from the
/// precomputed state of the first block: SHA-256 for `n = 16`, SHA-512
/// otherwise.
pub fn thash<const N: usize>(seed: &Seed<N>, adrs: &Adrs, m: &[u8]) -> [u8; N] {
    let mut buf: Vec<u8> = Vec::new();
    buf.extend_from_slice(&adrs.compress());
    buf.extend_from_slice(m);
    let mut out = [0u8; N];
    if N == 16 {
        let d = sha256_from(&seed.state, 64, &buf);
        out.copy_from_slice(&d[0..N]);
    } else {
        let d = sha512::sha512_from(&seed.state512, 128, &buf);
        out.copy_from_slice(&d[0..N]);
    }
    out
}

/// A SHA-256 or SHA-512 hash of a message given piece by piece: whole blocks are compressed
/// where they lie, and only what is left of a block is kept, in the stream, until the next
/// piece completes it. The stream is a value on its owner's stack; the message is never copied
/// anywhere else.
macro_rules! sha_stream {
    ($(#[$doc:meta])* $name:ident, $sha:ident, $from:ident, $w:ty, $b:literal, $d:literal) => {
        $(#[$doc])*
        pub struct $name {
            /// The hash state after the first `compressed` bytes of the message.
            state: [$w; 8],
            /// The `fill` bytes after those (fewer than a block).
            buf: [u8; $b],
            fill: usize,
            /// A multiple of the block size.
            compressed: usize,
        }

        impl $name {
            /// The hash of a message whose first `compressed` bytes (a multiple of the block
            /// size) are compressed into `state`, before anything else is appended.
            pub fn resume(state: [$w; 8], compressed: usize) -> $name {
                $name { state, buf: [0u8; $b], fill: 0, compressed }
            }

            /// Append `m` to the message.
            pub fn absorb(&mut self, m: &[u8]) {
                let fill = self.fill;
                let room = $b - fill;
                if m.len() < room {
                    // Still short of a block.
                    self.buf[fill..fill + m.len()].copy_from_slice(m);
                    self.fill = fill + m.len();
                } else {
                    // Complete the block: what is kept and the first `room` bytes of `m`.
                    self.buf[fill..$b].copy_from_slice(&m[0..room]);
                    let mut state = crate::$sha::compress(&self.state, &self.buf, 0);
                    let mut compressed = self.compressed + $b;
                    let mut at = room;
                    // The following whole blocks, where they lie.
                    while m.len() - at >= $b {
                        state = crate::$sha::compress(&state, m, at);
                        compressed += $b;
                        at += $b;
                    }
                    let rest = m.len() - at;
                    self.buf[0..rest].copy_from_slice(&m[at..m.len()]);
                    self.state = state;
                    self.compressed = compressed;
                    self.fill = rest;
                }
            }

            /// The digest of the message.
            pub fn finish(self) -> [u8; $d] {
                crate::$sha::$from(&self.state, self.compressed, &self.buf[0..self.fill])
            }
        }
    };
}

sha_stream!(
    /// SHA-256 of a message given piece by piece.
    Sha256Stream, sha256, sha256_from, u32, 64, 32
);
sha_stream!(
    /// SHA-512 of a message given piece by piece.
    Sha512Stream, sha512, sha512_from, u64, 128, 64
);

/// `PRF_msg(SK.prf, opt_rand, M) = Trunc_n(HMAC-SHA-x(SK.prf, opt_rand ‖ M))`,
/// SHA-256 for `n = 16` and SHA-512 otherwise, of a message `M` given piece by piece:
/// [`PrfMsg::begin`], [`PrfMsg::absorb`] on each piece in order, then [`PrfMsg::finish`].
///
/// HMAC hashes `(K ⊕ ipad) ‖ text` and then `(K ⊕ opad) ‖ that digest`. The
/// two key blocks are built on the stack and compressed first, so `SK.prf` itself is
/// never written to the heap; nor is anything derived from it, nor `opt_rand` (the hedged
/// randomizer): the stream (the inner hash and the outer state) is a value on its owner's
/// stack, and the outer hash's final block is built on the stack and compressed directly. The
/// message is hashed where it lies. Only the half for the hash that `N` selects is used.
pub struct PrfMsg<const N: usize> {
    inner256: Sha256Stream,
    outer256: [u32; 8],
    inner512: Sha512Stream,
    outer512: [u64; 8],
}

impl<const N: usize> PrfMsg<N> {
    /// The stream after the inner key block and `opt_rand`.
    pub fn begin(sk_prf: &[u8; N], opt_rand: &[u8; N]) -> PrfMsg<N> {
        if N == 16 {
            let mut ipad = [0x36u8; 64];
            let mut opad = [0x5cu8; 64];
            let mut i = 0;
            while i < N {
                ipad[i] = sk_prf[i] ^ 0x36;
                opad[i] = sk_prf[i] ^ 0x5c;
                i += 1;
            }
            let mut inner256 = Sha256Stream::resume(compress(&H0, &ipad, 0), 64);
            inner256.absorb(opt_rand);
            PrfMsg {
                inner256,
                outer256: compress(&H0, &opad, 0),
                inner512: Sha512Stream::resume([0; 8], 0),
                outer512: [0; 8],
            }
        } else {
            let mut ipad = [0x36u8; 128];
            let mut opad = [0x5cu8; 128];
            let mut i = 0;
            while i < N {
                ipad[i] = sk_prf[i] ^ 0x36;
                opad[i] = sk_prf[i] ^ 0x5c;
                i += 1;
            }
            let mut inner512 = Sha512Stream::resume(sha512::compress(&sha512::H0, &ipad, 0), 128);
            inner512.absorb(opt_rand);
            PrfMsg {
                inner256: Sha256Stream::resume([0; 8], 0),
                outer256: [0; 8],
                inner512,
                outer512: sha512::compress(&sha512::H0, &opad, 0),
            }
        }
    }

    /// Append `m` to the message.
    pub fn absorb(&mut self, m: &[u8]) {
        if N == 16 {
            self.inner256.absorb(m);
        } else {
            self.inner512.absorb(m);
        }
    }

    /// `PRF_msg` of the message.
    pub fn finish(self) -> [u8; N] {
        let mut out = [0u8; N];
        if N == 16 {
            let inner = self.inner256.finish();
            // The outer hash's only block after the key block, on the stack:
            // `inner ‖ 0x80 ‖ 0… ‖ bit length (64 + 32)·8 = 0x0300`.
            let mut fin = [0u8; 64];
            fin[0..32].copy_from_slice(&inner);
            fin[32] = 0x80;
            fin[62] = 0x03;
            let d = digest(&compress(&self.outer256, &fin, 0));
            out.copy_from_slice(&d[0..N]);
        } else {
            let inner = self.inner512.finish();
            // Likewise: `inner ‖ 0x80 ‖ 0… ‖ bit length (128 + 64)·8 = 0x0600`
            // as a 128-bit integer.
            let mut fin = [0u8; 128];
            fin[0..64].copy_from_slice(&inner);
            fin[64] = 0x80;
            fin[126] = 0x06;
            let d = sha512::digest(&sha512::compress(&self.outer512, &fin, 0));
            out.copy_from_slice(&d[0..N]);
        }
        out
    }
}

/// `PRF_msg(SK.prf, opt_rand, M)` of a whole message: [`PrfMsg`] on the one piece `M`.
pub fn prf_msg<const N: usize>(sk_prf: &[u8; N], opt_rand: &[u8; N], m: &[u8]) -> [u8; N] {
    let mut s = PrfMsg::<N>::begin(sk_prf, opt_rand);
    s.absorb(m);
    s.finish()
}

/// MGF1 with SHA-256 (RFC 8017 Appendix B.2.1): the first `len` bytes of
/// `SHA-256(seed ‖ 0) ‖ SHA-256(seed ‖ 1) ‖ …` with 4-byte counters.
pub fn mgf1_sha256(seed: &[u8], len: usize) -> Vec<u8> {
    let mut t: Vec<u8> = Vec::new();
    let mut c: u32 = 0;
    while t.len() < len {
        let mut buf: Vec<u8> = Vec::new();
        buf.extend_from_slice(seed);
        buf.extend_from_slice(&[(c >> 24) as u8, (c >> 16) as u8, (c >> 8) as u8, c as u8]);
        let d = sha256(&buf);
        t.extend_from_slice(&d);
        c += 1;
    }
    let mut out: Vec<u8> = Vec::new();
    out.extend_from_slice(&t[0..len]);
    out
}

/// MGF1 with SHA-512.
pub fn mgf1_sha512(seed: &[u8], len: usize) -> Vec<u8> {
    let mut t: Vec<u8> = Vec::new();
    let mut c: u32 = 0;
    while t.len() < len {
        let mut buf: Vec<u8> = Vec::new();
        buf.extend_from_slice(seed);
        buf.extend_from_slice(&[(c >> 24) as u8, (c >> 16) as u8, (c >> 8) as u8, c as u8]);
        let d = sha512::sha512(&buf);
        t.extend_from_slice(&d);
        c += 1;
    }
    let mut out: Vec<u8> = Vec::new();
    out.extend_from_slice(&t[0..len]);
    out
}

/// `H_msg(R, PK.seed, PK.root, M) =`
/// ` MGF1-SHA-x(R ‖ PK.seed ‖ SHA-x(R ‖ PK.seed ‖ PK.root ‖ M), m)`,
/// with SHA-256 for `n = 16` and SHA-512 otherwise, of a message `M` given piece by
/// piece: [`HMsg::begin`], [`HMsg::absorb`] on each piece in order, then [`HMsg::finish`].
/// The message is hashed where it lies: the allocations (the MGF1 seed and output) do not
/// depend on its length. Only the hash that `N` selects is used.
pub struct HMsg<const N: usize> {
    r: [u8; N],
    pk_seed: [u8; N],
    inner256: Sha256Stream,
    inner512: Sha512Stream,
}

impl<const N: usize> HMsg<N> {
    /// The stream after `R ‖ PK.seed ‖ PK.root`.
    pub fn begin(r: &[u8; N], pk_seed: &[u8; N], pk_root: &[u8; N]) -> HMsg<N> {
        let mut inner256 = Sha256Stream::resume(H0, 0);
        let mut inner512 = Sha512Stream::resume(sha512::H0, 0);
        if N == 16 {
            inner256.absorb(r);
            inner256.absorb(pk_seed);
            inner256.absorb(pk_root);
        } else {
            inner512.absorb(r);
            inner512.absorb(pk_seed);
            inner512.absorb(pk_root);
        }
        HMsg { r: *r, pk_seed: *pk_seed, inner256, inner512 }
    }

    /// Append `m` to the message.
    pub fn absorb(&mut self, m: &[u8]) {
        if N == 16 {
            self.inner256.absorb(m);
        } else {
            self.inner512.absorb(m);
        }
    }

    /// `H_msg` of the message: `p.m` bytes.
    pub fn finish(self, p: &Params) -> Vec<u8> {
        let mut seed: Vec<u8> = Vec::new();
        seed.extend_from_slice(&self.r);
        seed.extend_from_slice(&self.pk_seed);
        if N == 16 {
            let inner = self.inner256.finish();
            seed.extend_from_slice(&inner);
            mgf1_sha256(&seed, p.m)
        } else {
            let inner = self.inner512.finish();
            seed.extend_from_slice(&inner);
            mgf1_sha512(&seed, p.m)
        }
    }
}

/// `H_msg(R, PK.seed, PK.root, M)` of a whole message: [`HMsg`] on the one piece `M`.
/// Returns `m` bytes.
pub fn h_msg<const N: usize>(p: &Params, r: &[u8; N], pk_seed: &[u8; N], pk_root: &[u8; N], m: &[u8]) -> Vec<u8> {
    let mut s = HMsg::<N>::begin(r, pk_seed, pk_root);
    s.absorb(m);
    s.finish(p)
}

/// Iterated single-block hashing using the x86-64 platform backend.
#[cfg(all(feature = "platform-sha2", target_arch = "x86_64", target_feature = "sse2"))]
pub use crate::sha256::x86::chain_blocks;
