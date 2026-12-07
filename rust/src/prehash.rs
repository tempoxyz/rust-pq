//! HashSLH-DSA — FIPS 205 Pre-Hash Mode (Algorithms 23 and 25).
//!
//! Implements FIPS 205 §10.2.2 (`hash_slh_sign`) and §10.3.2 (`hash_slh_verify`) for all
//! twelve SHA-2 and SHAKE parameter sets, with pre-hashed (`*_prehashed`) entry points for
//! callers that hash large messages themselves and, with `cache`, cached signing
//! variants backed by `crate::cache::TopTreeCache`.
//!
//! [`PreHash`] lists every pre-hash function FIPS 205 §10.2.2 approves: SHA-224, SHA-256,
//! SHA-384, SHA-512, SHA-512/224, SHA-512/256, SHA3-224, SHA3-256, SHA3-384, SHA3-512,
//! SHAKE128 (256-bit output) and SHAKE256 (512-bit output). Each variant carries its own
//! OID and digest length, so a digest cannot be labelled with another function's OID.
//!
//! All functions are accepted for every set, as Algorithms 23 and 25 allow;
//! [`PreHash::security_bits`] lets callers enforce FIPS 205's strength recommendation.
//! The generic functions are public only with `hazmat`.

use alloc::vec;
use alloc::vec::Vec;
use crate::family::HashFamily;
use crate::params::{Params, SecurityParam, ValidSecurityParam};
use crate::util::block;

/// DER-encoded OID for SHA-256 (`2.16.840.1.101.3.4.2.1`).
pub const OID_SHA256: [u8; 11] = oid(0x01);
/// DER-encoded OID for SHA-384 (`2.16.840.1.101.3.4.2.2`).
pub const OID_SHA384: [u8; 11] = oid(0x02);
/// DER-encoded OID for SHA-512 (`2.16.840.1.101.3.4.2.3`).
pub const OID_SHA512: [u8; 11] = oid(0x03);
/// DER-encoded OID for SHA-224 (`2.16.840.1.101.3.4.2.4`).
pub const OID_SHA224: [u8; 11] = oid(0x04);
/// DER-encoded OID for SHA-512/224 (`2.16.840.1.101.3.4.2.5`).
pub const OID_SHA512_224: [u8; 11] = oid(0x05);
/// DER-encoded OID for SHA-512/256 (`2.16.840.1.101.3.4.2.6`).
pub const OID_SHA512_256: [u8; 11] = oid(0x06);
/// DER-encoded OID for SHA3-224 (`2.16.840.1.101.3.4.2.7`).
pub const OID_SHA3_224: [u8; 11] = oid(0x07);
/// DER-encoded OID for SHA3-256 (`2.16.840.1.101.3.4.2.8`).
pub const OID_SHA3_256: [u8; 11] = oid(0x08);
/// DER-encoded OID for SHA3-384 (`2.16.840.1.101.3.4.2.9`).
pub const OID_SHA3_384: [u8; 11] = oid(0x09);
/// DER-encoded OID for SHA3-512 (`2.16.840.1.101.3.4.2.10`).
pub const OID_SHA3_512: [u8; 11] = oid(0x0a);
/// DER-encoded OID for SHAKE128 (`2.16.840.1.101.3.4.2.11`).
pub const OID_SHAKE128: [u8; 11] = oid(0x0b);
/// DER-encoded OID for SHAKE256 (`2.16.840.1.101.3.4.2.12`).
pub const OID_SHAKE256: [u8; 11] = oid(0x0c);

/// `OBJECT IDENTIFIER 2.16.840.1.101.3.4.2.<arc>` in DER.
const fn oid(arc: u8) -> [u8; 11] {
    [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, arc]
}

/// Maximum length of the FIPS 205 HashSLH-DSA formatted message `M'`:
/// `1 (domain) + 1 (|ctx|) + 255 (ctx) + 11 (OID) + 64 (max PH(M)) = 332` bytes.
const MAX_MP_LEN: usize = 1 + 1 + 255 + 11 + 64;

/// SHA-224 initial hash value (FIPS 180-4 §5.3.2).
const H0_SHA224: [u32; 8] = [
    0xc105_9ed8, 0x367c_d507, 0x3070_dd17, 0xf70e_5939, 0xffc0_0b31, 0x6858_1511, 0x64f9_8fa7, 0xbefa_4fa4,
];
/// SHA-384 initial hash value (FIPS 180-4 §5.3.4).
const H0_SHA384: [u64; 8] = [
    0xcbbb_9d5d_c105_9ed8, 0x629a_292a_367c_d507, 0x9159_015a_3070_dd17, 0x152f_ecd8_f70e_5939,
    0x6733_2667_ffc0_0b31, 0x8eb4_4a87_6858_1511, 0xdb0c_2e0d_64f9_8fa7, 0x47b5_481d_befa_4fa4,
];
/// SHA-512/224 initial hash value (FIPS 180-4 §5.3.6.1).
const H0_SHA512_224: [u64; 8] = [
    0x8c3d_37c8_1954_4da2, 0x73e1_9966_89dc_d4d6, 0x1dfa_b7ae_32ff_9c82, 0x679d_d514_582f_9fcf,
    0x0f6d_2b69_7bd4_4da8, 0x77e3_6f73_04c4_8942, 0x3f9d_85a8_6a1d_36c8, 0x1112_e6ad_91d6_92a1,
];
/// SHA-512/256 initial hash value (FIPS 180-4 §5.3.6.2).
const H0_SHA512_256: [u64; 8] = [
    0x2231_2194_fc2b_f72c, 0x9f55_5fa3_c84c_64c2, 0x2393_b86b_6f53_b151, 0x9638_7719_5940_eabd,
    0x9628_3ee2_a88e_ffe3, 0xbe5e_1e25_5386_3992, 0x2b01_99fc_2c85_b8aa, 0x0eb7_2ddc_81c5_2ca2,
];

/// Approved pre-hash function for HashSLH-DSA (FIPS 205 §10.2.2 / §10.3.2).
///
/// Non-exhaustive: match with a wildcard arm.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum PreHash {
    /// SHA-224 (28-byte digest, OID `2.16.840.1.101.3.4.2.4`).
    Sha224,
    /// SHA-256 (32-byte digest, OID `2.16.840.1.101.3.4.2.1`).
    Sha256,
    /// SHA-384 (48-byte digest, OID `2.16.840.1.101.3.4.2.2`).
    Sha384,
    /// SHA-512 (64-byte digest, OID `2.16.840.1.101.3.4.2.3`).
    Sha512,
    /// SHA-512/224 (28-byte digest, OID `2.16.840.1.101.3.4.2.5`).
    Sha512_224,
    /// SHA-512/256 (32-byte digest, OID `2.16.840.1.101.3.4.2.6`).
    Sha512_256,
    /// SHA3-224 (28-byte digest, OID `2.16.840.1.101.3.4.2.7`).
    Sha3_224,
    /// SHA3-256 (32-byte digest, OID `2.16.840.1.101.3.4.2.8`).
    Sha3_256,
    /// SHA3-384 (48-byte digest, OID `2.16.840.1.101.3.4.2.9`).
    Sha3_384,
    /// SHA3-512 (64-byte digest, OID `2.16.840.1.101.3.4.2.10`).
    Sha3_512,
    /// SHAKE128 with 256-bit (32-byte) output (OID `2.16.840.1.101.3.4.2.11`).
    Shake128,
    /// SHAKE256 with 512-bit (64-byte) output (OID `2.16.840.1.101.3.4.2.12`).
    Shake256,
}

impl PreHash {
    /// The 11-byte DER-encoded ASN.1 OBJECT IDENTIFIER for this pre-hash function.
    #[inline]
    #[must_use]
    pub const fn oid_der(self) -> &'static [u8; 11] {
        match self {
            PreHash::Sha224 => &OID_SHA224,
            PreHash::Sha256 => &OID_SHA256,
            PreHash::Sha384 => &OID_SHA384,
            PreHash::Sha512 => &OID_SHA512,
            PreHash::Sha512_224 => &OID_SHA512_224,
            PreHash::Sha512_256 => &OID_SHA512_256,
            PreHash::Sha3_224 => &OID_SHA3_224,
            PreHash::Sha3_256 => &OID_SHA3_256,
            PreHash::Sha3_384 => &OID_SHA3_384,
            PreHash::Sha3_512 => &OID_SHA3_512,
            PreHash::Shake128 => &OID_SHAKE128,
            PreHash::Shake256 => &OID_SHAKE256,
        }
    }

    /// Expected byte length of `PH(M)` for this pre-hash function.
    #[inline]
    #[must_use]
    pub const fn digest_len(self) -> usize {
        match self {
            PreHash::Sha224 | PreHash::Sha512_224 | PreHash::Sha3_224 => 28,
            PreHash::Sha256 | PreHash::Sha512_256 | PreHash::Sha3_256 | PreHash::Shake128 => 32,
            PreHash::Sha384 | PreHash::Sha3_384 => 48,
            PreHash::Sha512 | PreHash::Sha3_512 | PreHash::Shake256 => 64,
        }
    }

    /// Collision resistance of `PH` in bits: half the digest length, and 128 for SHAKE128.
    /// FIPS 205 recommends at least 128 for the 128-bit sets, 192 for the 192-bit sets and
    /// 256 for the 256-bit sets.
    #[must_use]
    pub const fn security_bits(self) -> usize {
        match self {
            PreHash::Shake128 => 128,
            _ => self.digest_len() * 4,
        }
    }

    /// Computes `PH(message)` as a newly allocated `Vec<u8>`.
    #[must_use]
    pub fn hash(self, message: &[u8]) -> Vec<u8> {
        let (buf, len) = self.hash_stack(message);
        let mut out = vec![0u8; len];
        out.copy_from_slice(&buf[..len]);
        out
    }

    /// Computes `PH(message)` into a fixed 64-byte stack buffer, returning `(buf, len)`.
    fn hash_stack(self, message: &[u8]) -> ([u8; 64], usize) {
        let mut out = [0u8; 64];
        let len = self.digest_len();
        match self {
            PreHash::Sha224 => {
                let d = crate::sha256::sha256_from(&H0_SHA224, 0, message);
                out[..28].copy_from_slice(&d[..28]);
            }
            PreHash::Sha256 => out[..32].copy_from_slice(&crate::sha256::sha256(message)),
            PreHash::Sha384 => {
                let d = crate::sha512::sha512_from(&H0_SHA384, 0, message);
                out[..48].copy_from_slice(&d[..48]);
            }
            PreHash::Sha512 => out.copy_from_slice(&crate::sha512::sha512(message)),
            PreHash::Sha512_224 => {
                let d = crate::sha512::sha512_from(&H0_SHA512_224, 0, message);
                out[..28].copy_from_slice(&d[..28]);
            }
            PreHash::Sha512_256 => {
                let d = crate::sha512::sha512_from(&H0_SHA512_256, 0, message);
                out[..32].copy_from_slice(&d[..32]);
            }
            PreHash::Sha3_224 => keccak_sponge(200 - 2 * 28, 0x06, message, &mut out[..28]),
            PreHash::Sha3_256 => keccak_sponge(200 - 2 * 32, 0x06, message, &mut out[..32]),
            PreHash::Sha3_384 => keccak_sponge(200 - 2 * 48, 0x06, message, &mut out[..48]),
            PreHash::Sha3_512 => keccak_sponge(200 - 2 * 64, 0x06, message, &mut out[..64]),
            PreHash::Shake128 => shake128(message, &mut out[..32]),
            PreHash::Shake256 => crate::shake256::shake256(message, &mut out[..64]),
        }
        (out, len)
    }
}

// ============================================================================
// SHAKE128 (FIPS 202 §6.2: rate = 168 bytes / 1344 bits, domain byte = 0x1f)
// ============================================================================

const RATE_SHAKE128: usize = 168;

const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

#[inline(always)]
fn rho_pi(a: &[u64; 25], d: &[u64; 5]) -> [u64; 25] {
    [
        (a[0] ^ d[0]).rotate_left(0), (a[6] ^ d[1]).rotate_left(44), (a[12] ^ d[2]).rotate_left(43), (a[18] ^ d[3]).rotate_left(21), (a[24] ^ d[4]).rotate_left(14),
        (a[3] ^ d[3]).rotate_left(28), (a[9] ^ d[4]).rotate_left(20), (a[10] ^ d[0]).rotate_left(3), (a[16] ^ d[1]).rotate_left(45), (a[22] ^ d[2]).rotate_left(61),
        (a[1] ^ d[1]).rotate_left(1), (a[7] ^ d[2]).rotate_left(6), (a[13] ^ d[3]).rotate_left(25), (a[19] ^ d[4]).rotate_left(8), (a[20] ^ d[0]).rotate_left(18),
        (a[4] ^ d[4]).rotate_left(27), (a[5] ^ d[0]).rotate_left(36), (a[11] ^ d[1]).rotate_left(10), (a[17] ^ d[2]).rotate_left(15), (a[23] ^ d[3]).rotate_left(56),
        (a[2] ^ d[2]).rotate_left(62), (a[8] ^ d[3]).rotate_left(55), (a[14] ^ d[4]).rotate_left(39), (a[15] ^ d[0]).rotate_left(41), (a[21] ^ d[1]).rotate_left(2),
    ]
}

#[inline(always)]
fn chi(b: &[u64; 25]) -> [u64; 25] {
    [
        b[0] ^ (!b[1] & b[2]), b[1] ^ (!b[2] & b[3]), b[2] ^ (!b[3] & b[4]), b[3] ^ (!b[4] & b[0]), b[4] ^ (!b[0] & b[1]),
        b[5] ^ (!b[6] & b[7]), b[6] ^ (!b[7] & b[8]), b[7] ^ (!b[8] & b[9]), b[8] ^ (!b[9] & b[5]), b[9] ^ (!b[5] & b[6]),
        b[10] ^ (!b[11] & b[12]), b[11] ^ (!b[12] & b[13]), b[12] ^ (!b[13] & b[14]), b[13] ^ (!b[14] & b[10]), b[14] ^ (!b[10] & b[11]),
        b[15] ^ (!b[16] & b[17]), b[16] ^ (!b[17] & b[18]), b[17] ^ (!b[18] & b[19]), b[18] ^ (!b[19] & b[15]), b[19] ^ (!b[15] & b[16]),
        b[20] ^ (!b[21] & b[22]), b[21] ^ (!b[22] & b[23]), b[22] ^ (!b[23] & b[24]), b[23] ^ (!b[24] & b[20]), b[24] ^ (!b[20] & b[21]),
    ]
}

fn round(a: &[u64; 25], rc: u64) -> [u64; 25] {
    let mut parity = [0u64; 5];
    let mut x = 0;
    while x < 5 {
        parity[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        x += 1;
    }
    let mut d = [0u64; 5];
    let mut x = 0;
    while x < 5 {
        d[x] = parity[(x + 4) % 5] ^ parity[(x + 1) % 5].rotate_left(1);
        x += 1;
    }
    let b = rho_pi(a, &d);
    let mut out = chi(&b);
    out[0] ^= rc;
    out
}

/// Portable 24-round Keccak-f[1600] permutation (FIPS 202 §3.3).
fn keccak_f1600_portable(state: &mut [u64; 25]) {
    let mut i = 0;
    while i < 24 {
        *state = round(state, RC[i]);
        i += 1;
    }
}

/// Applies one 24-round Keccak-f[1600] permutation in place.
#[inline]
fn keccak_f1600(state: &mut [u64; 25]) {
    keccak_f1600_portable(state);
}

/// SHAKE128 extendable-output function (FIPS 202 §6.2) with caller-selected output length.
///
/// Rate = 168 bytes (1344 bits), domain separator = `0x1f`.
pub fn shake128(input: &[u8], output: &mut [u8]) {
    keccak_sponge(RATE_SHAKE128, 0x1f, input, output);
}

/// The Keccak[1600] sponge of FIPS 202 with rate `rate` bytes (a multiple of 8, below 200)
/// and the domain bits `domain` (with the first padding bit): `0x06` for SHA3, `0x1f` for
/// SHAKE.
fn keccak_sponge(rate: usize, domain: u8, input: &[u8], output: &mut [u8]) {
    let mut lanes = [0u64; 25];
    let mut pos = 0usize;
    let mut i = 0usize;

    // Fast path: absorb full 8-byte words whenever lane-aligned.
    while input.len() - i >= 8 && pos.is_multiple_of(8) {
        let word = u64::from_le_bytes([
            input[i],
            input[i + 1],
            input[i + 2],
            input[i + 3],
            input[i + 4],
            input[i + 5],
            input[i + 6],
            input[i + 7],
        ]);
        lanes[pos / 8] ^= word;
        pos += 8;
        i += 8;
        if pos == rate {
            keccak_f1600(&mut lanes);
            pos = 0;
        }
    }
    while i < input.len() {
        lanes[pos / 8] ^= (input[i] as u64) << (8 * (pos % 8));
        pos += 1;
        if pos == rate {
            keccak_f1600(&mut lanes);
            pos = 0;
        }
        i += 1;
    }

    // Domain separator and the pad10*1 final bit at byte `rate - 1`.
    lanes[pos / 8] ^= u64::from(domain) << (8 * (pos % 8));
    lanes[rate / 8 - 1] ^= 1u64 << 63;
    keccak_f1600(&mut lanes);

    // Squeeze arbitrary-length output.
    let mut out_pos = 0usize;
    let mut out_i = 0usize;
    while out_i < output.len() {
        if out_pos == rate {
            keccak_f1600(&mut lanes);
            out_pos = 0;
        }
        output[out_i] = (lanes[out_pos / 8] >> (8 * (out_pos % 8))) as u8;
        out_pos += 1;
        out_i += 1;
    }
}

// ============================================================================
// FIPS 205 Algorithm 23 / 25 framing: M' = toByte(1, 1) || toByte(|ctx|, 1) || ctx || OID || PH(M)
// ============================================================================

/// Builds the HashSLH-DSA formatted message `M'` on the stack.
/// Returns `None` if `ctx.len() > 255` or `digest.len() != ph.digest_len()`.
#[inline]
fn format_prehash_message(ctx: &[u8], ph: PreHash, digest: &[u8]) -> Option<([u8; MAX_MP_LEN], usize)> {
    if ctx.len() > 255 || digest.len() != ph.digest_len() {
        return None;
    }
    let oid = ph.oid_der();
    let total = 2 + ctx.len() + oid.len() + digest.len();
    let mut mp = [0u8; MAX_MP_LEN];
    mp[0] = 1;
    mp[1] = ctx.len() as u8;
    let mut off = 2;
    mp[off..off + ctx.len()].copy_from_slice(ctx);
    off += ctx.len();
    mp[off..off + oid.len()].copy_from_slice(oid);
    off += oid.len();
    mp[off..off + digest.len()].copy_from_slice(digest);
    Some((mp, total))
}

fn sk_ok<const N: usize>(p: &Params, sk: &[u8]) -> bool {
    N == p.n && sk.len() == 4 * N
}

fn pk_ok<const N: usize>(p: &Params, pk: &[u8]) -> bool {
    N == p.n && pk.len() == 2 * N
}

/// The generic functions: the hash family, the parameter set and `N` are separate
/// arguments, and nothing checks that they belong together. Public with `hazmat`.
pub(crate) mod generic {
    use super::*;
    #[cfg(feature = "cache")]
    use crate::cache::TopTreeCache;

    // ============================================================================
    // Generic HashSLH-DSA API (Algorithms 23 & 25)
    // ============================================================================

    /// Algorithm 23 (`hash_slh_sign`) with an externally computed pre-hash `digest = PH(M)`.
    ///
    /// Returns `None` if `ctx.len() > 255` or `digest.len() != ph.digest_len()`.
    #[must_use]
    #[inline(never)]
    pub fn hash_slh_sign_prehashed<const N: usize>(
        family: HashFamily,
        p: &Params,
        digest: &[u8],
        ctx: &[u8],
        ph: PreHash,
        sk: &[u8],
        addrnd: &[u8; N],
    ) -> Option<Vec<u8>>
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        if !sk_ok::<N>(p, sk) {
            return None;
        }
        let (mp, len) = format_prehash_message(ctx, ph, digest)?;
        let sig = match family {
            HashFamily::Sha2 => crate::slh::slh_sign_internal::<N>(p, &mp[..len], sk, addrnd),
            HashFamily::Shake => crate::shake::slh::slh_sign_internal::<N>(p, &mp[..len], sk, addrnd),
        };
        Some(sig)
    }

    /// Deterministic Algorithm 23 (`hash_slh_sign`) with an externally computed `digest = PH(M)`.
    ///
    /// Returns `None` if `ctx.len() > 255` or `digest.len() != ph.digest_len()`.
    #[must_use]
    pub fn hash_slh_sign_prehashed_deterministic<const N: usize>(
        family: HashFamily,
        p: &Params,
        digest: &[u8],
        ctx: &[u8],
        ph: PreHash,
        sk: &[u8],
    ) -> Option<Vec<u8>>
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        if !sk_ok::<N>(p, sk) {
            return None;
        }
        let pk_seed = block::<N>(sk, 2);
        hash_slh_sign_prehashed::<N>(family, p, digest, ctx, ph, sk, &pk_seed)
    }

    /// Algorithm 23 (`hash_slh_sign`), hedged: hashes `m` with `ph` and signs the formatted message.
    ///
    /// Returns `None` if `ctx.len() > 255`.
    #[must_use]
    pub fn hash_slh_sign<const N: usize>(
        family: HashFamily,
        p: &Params,
        m: &[u8],
        ctx: &[u8],
        ph: PreHash,
        sk: &[u8],
        addrnd: &[u8; N],
    ) -> Option<Vec<u8>>
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        if ctx.len() > 255 {
            return None;
        }
        let (digest, dlen) = ph.hash_stack(m);
        hash_slh_sign_prehashed::<N>(family, p, &digest[..dlen], ctx, ph, sk, addrnd)
    }

    /// Algorithm 23 (`hash_slh_sign`), deterministic variant.
    ///
    /// Returns `None` if `ctx.len() > 255`.
    #[must_use]
    pub fn hash_slh_sign_deterministic<const N: usize>(
        family: HashFamily,
        p: &Params,
        m: &[u8],
        ctx: &[u8],
        ph: PreHash,
        sk: &[u8],
    ) -> Option<Vec<u8>>
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        if ctx.len() > 255 || !sk_ok::<N>(p, sk) {
            return None;
        }
        let pk_seed = block::<N>(sk, 2);
        hash_slh_sign::<N>(family, p, m, ctx, ph, sk, &pk_seed)
    }

    /// Algorithm 25 (`hash_slh_verify`) with an externally computed `digest = PH(M)`.
    ///
    /// Returns `false` if `ctx.len() > 255`, `digest.len() != ph.digest_len()`, or the signature is invalid.
    #[must_use]
    pub fn hash_slh_verify_prehashed<const N: usize>(
        family: HashFamily,
        p: &Params,
        digest: &[u8],
        sig: &[u8],
        ctx: &[u8],
        ph: PreHash,
        pk: &[u8],
    ) -> bool
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        if !pk_ok::<N>(p, pk) || sig.len() != p.sig_bytes() {
            return false;
        }
        let Some((mp, len)) = format_prehash_message(ctx, ph, digest) else {
            return false;
        };
        match family {
            HashFamily::Sha2 => crate::slh::slh_verify_internal::<N>(p, &mp[..len], sig, pk),
            HashFamily::Shake => crate::shake::slh::slh_verify_internal::<N>(p, &mp[..len], sig, pk),
        }
    }

    /// Algorithm 25 (`hash_slh_verify`): hashes `m` with `ph` and verifies `sig`.
    ///
    /// Returns `false` if `ctx.len() > 255` or the signature is invalid.
    #[must_use]
    pub fn hash_slh_verify<const N: usize>(
        family: HashFamily,
        p: &Params,
        m: &[u8],
        sig: &[u8],
        ctx: &[u8],
        ph: PreHash,
        pk: &[u8],
    ) -> bool
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        if ctx.len() > 255 || !pk_ok::<N>(p, pk) || sig.len() != p.sig_bytes() {
            return false;
        }
        let (digest, dlen) = ph.hash_stack(m);
        hash_slh_verify_prehashed::<N>(family, p, &digest[..dlen], sig, ctx, ph, pk)
    }

    // ============================================================================
    // Cached HashSLH-DSA signing (combining Algorithm 23 + TopTreeCache)
    // ============================================================================

    #[cfg(feature = "cache")]
    /// Algorithm 23 (`hash_slh_sign`) on a pre-computed `digest = PH(M)` using a [`TopTreeCache`].
    #[must_use]
    pub fn hash_slh_sign_prehashed_cached<const N: usize>(
        p: &Params,
        digest: &[u8],
        ctx: &[u8],
        ph: PreHash,
        sk: &[u8],
        addrnd: &[u8; N],
        cache: &TopTreeCache<N>,
    ) -> Option<Vec<u8>>
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        let (mp, len) = format_prehash_message(ctx, ph, digest)?;
        cache.sign_internal_raw(p, &mp[..len], sk, addrnd)
    }

    #[cfg(feature = "cache")]
    /// Deterministic Algorithm 23 (`hash_slh_sign`) on a pre-computed `digest` using a [`TopTreeCache`].
    #[must_use]
    pub fn hash_slh_sign_prehashed_deterministic_cached<const N: usize>(
        p: &Params,
        digest: &[u8],
        ctx: &[u8],
        ph: PreHash,
        sk: &[u8],
        cache: &TopTreeCache<N>,
    ) -> Option<Vec<u8>>
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        if !sk_ok::<N>(p, sk) {
            return None;
        }
        let pk_seed = block::<N>(sk, 2);
        hash_slh_sign_prehashed_cached::<N>(p, digest, ctx, ph, sk, &pk_seed, cache)
    }

    #[cfg(feature = "cache")]
    /// Algorithm 23 (`hash_slh_sign`), hedged, using a [`TopTreeCache`].
    #[must_use]
    pub fn hash_slh_sign_cached<const N: usize>(
        p: &Params,
        m: &[u8],
        ctx: &[u8],
        ph: PreHash,
        sk: &[u8],
        addrnd: &[u8; N],
        cache: &TopTreeCache<N>,
    ) -> Option<Vec<u8>>
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        if ctx.len() > 255 {
            return None;
        }
        let (digest, dlen) = ph.hash_stack(m);
        hash_slh_sign_prehashed_cached::<N>(p, &digest[..dlen], ctx, ph, sk, addrnd, cache)
    }

    #[cfg(feature = "cache")]
    /// Algorithm 23 (`hash_slh_sign`), deterministic, using a [`TopTreeCache`].
    #[must_use]
    pub fn hash_slh_sign_deterministic_cached<const N: usize>(
        p: &Params,
        m: &[u8],
        ctx: &[u8],
        ph: PreHash,
        sk: &[u8],
        cache: &TopTreeCache<N>,
    ) -> Option<Vec<u8>>
    where
        SecurityParam<N>: ValidSecurityParam,
    {
        if ctx.len() > 255 || !sk_ok::<N>(p, sk) {
            return None;
        }
        let pk_seed = block::<N>(sk, 2);
        hash_slh_sign_cached::<N>(p, m, ctx, ph, sk, &pk_seed, cache)
    }

}

#[cfg(feature = "hazmat")]
pub use generic::*;
#[cfg(not(feature = "hazmat"))]
use generic::*;

// ============================================================================
// Typed per-parameter-set modules for all 12 FIPS 205 sets
// ============================================================================

macro_rules! prehash_set {
    ($name:ident, $family:expr, $doc:expr) => {
        #[doc = $doc]
        pub mod $name {
            use alloc::vec::Vec;
            use super::PreHash;
            use crate::family::HashFamily;
            #[cfg(all(feature = "cache", feature = "hazmat"))]
            use crate::cache::TopTreeCache;
            use crate::$name::params::{N, PARAMS, PK_BYTES, SK_BYTES};

            /// Algorithm 23 (`hash_slh_sign`), hedged. `None` if `ctx.len() > 255`.
            #[must_use]
            pub fn hash_slh_sign(
                m: &[u8],
                ctx: &[u8],
                ph: PreHash,
                sk: &[u8; SK_BYTES],
                addrnd: &[u8; N],
            ) -> Option<Vec<u8>> {
                super::hash_slh_sign::<N>($family, &PARAMS, m, ctx, ph, sk, addrnd)
            }

            /// Algorithm 23 (`hash_slh_sign`), deterministic. `None` if `ctx.len() > 255`.
            #[must_use]
            pub fn hash_slh_sign_deterministic(
                m: &[u8],
                ctx: &[u8],
                ph: PreHash,
                sk: &[u8; SK_BYTES],
            ) -> Option<Vec<u8>> {
                super::hash_slh_sign_deterministic::<N>($family, &PARAMS, m, ctx, ph, sk)
            }

            /// Algorithm 25 (`hash_slh_verify`).
            #[must_use]
            pub fn hash_slh_verify(
                m: &[u8],
                sig: &[u8],
                ctx: &[u8],
                ph: PreHash,
                pk: &[u8; PK_BYTES],
            ) -> bool {
                super::hash_slh_verify::<N>($family, &PARAMS, m, sig, ctx, ph, pk)
            }

            /// Algorithm 23 (`hash_slh_sign`) on a caller-supplied pre-hash digest.
            #[must_use]
            pub fn hash_slh_sign_prehashed(
                digest: &[u8],
                ctx: &[u8],
                ph: PreHash,
                sk: &[u8; SK_BYTES],
                addrnd: &[u8; N],
            ) -> Option<Vec<u8>> {
                super::hash_slh_sign_prehashed::<N>($family, &PARAMS, digest, ctx, ph, sk, addrnd)
            }

            /// Deterministic Algorithm 23 on a caller-supplied pre-hash digest.
            #[must_use]
            pub fn hash_slh_sign_prehashed_deterministic(
                digest: &[u8],
                ctx: &[u8],
                ph: PreHash,
                sk: &[u8; SK_BYTES],
            ) -> Option<Vec<u8>> {
                super::hash_slh_sign_prehashed_deterministic::<N>(
                    $family, &PARAMS, digest, ctx, ph, sk,
                )
            }

            /// Algorithm 25 (`hash_slh_verify`) on a caller-supplied pre-hash digest.
            #[must_use]
            pub fn hash_slh_verify_prehashed(
                digest: &[u8],
                sig: &[u8],
                ctx: &[u8],
                ph: PreHash,
                pk: &[u8; PK_BYTES],
            ) -> bool {
                super::hash_slh_verify_prehashed::<N>($family, &PARAMS, digest, sig, ctx, ph, pk)
            }

            #[cfg(all(feature = "cache", feature = "hazmat"))]
            /// Cached Algorithm 23 (`hash_slh_sign`), hedged. Feature `hazmat`; otherwise
            /// use `CachedSigner::hash_slh_sign` in [`crate::cache`].
            #[must_use]
            pub fn hash_slh_sign_cached(
                m: &[u8],
                ctx: &[u8],
                ph: PreHash,
                sk: &[u8; SK_BYTES],
                addrnd: &[u8; N],
                cache: &TopTreeCache<N>,
            ) -> Option<Vec<u8>> {
                if cache.family() != $family {
                    return None;
                }
                super::hash_slh_sign_cached::<N>(&PARAMS, m, ctx, ph, sk, addrnd, cache)
            }

            #[cfg(all(feature = "cache", feature = "hazmat"))]
            /// Cached Algorithm 23 (`hash_slh_sign`), deterministic.
            #[must_use]
            pub fn hash_slh_sign_deterministic_cached(
                m: &[u8],
                ctx: &[u8],
                ph: PreHash,
                sk: &[u8; SK_BYTES],
                cache: &TopTreeCache<N>,
            ) -> Option<Vec<u8>> {
                if cache.family() != $family {
                    return None;
                }
                super::hash_slh_sign_deterministic_cached::<N>(&PARAMS, m, ctx, ph, sk, cache)
            }

            #[cfg(all(feature = "cache", feature = "hazmat"))]
            /// Cached Algorithm 23 on a caller-supplied pre-hash digest, hedged.
            #[must_use]
            pub fn hash_slh_sign_prehashed_cached(
                digest: &[u8],
                ctx: &[u8],
                ph: PreHash,
                sk: &[u8; SK_BYTES],
                addrnd: &[u8; N],
                cache: &TopTreeCache<N>,
            ) -> Option<Vec<u8>> {
                if cache.family() != $family {
                    return None;
                }
                super::hash_slh_sign_prehashed_cached::<N>(
                    &PARAMS, digest, ctx, ph, sk, addrnd, cache,
                )
            }

            #[cfg(all(feature = "cache", feature = "hazmat"))]
            /// Cached Algorithm 23 on a caller-supplied pre-hash digest, deterministic.
            #[must_use]
            pub fn hash_slh_sign_prehashed_deterministic_cached(
                digest: &[u8],
                ctx: &[u8],
                ph: PreHash,
                sk: &[u8; SK_BYTES],
                cache: &TopTreeCache<N>,
            ) -> Option<Vec<u8>> {
                if cache.family() != $family {
                    return None;
                }
                super::hash_slh_sign_prehashed_deterministic_cached::<N>(
                    &PARAMS, digest, ctx, ph, sk, cache,
                )
            }
        }
    };
}

prehash_set!(sha2_128s, HashFamily::Sha2, "HashSLH-DSA for SLH-DSA-SHA2-128s.");
prehash_set!(sha2_128f, HashFamily::Sha2, "HashSLH-DSA for SLH-DSA-SHA2-128f.");
prehash_set!(sha2_192s, HashFamily::Sha2, "HashSLH-DSA for SLH-DSA-SHA2-192s.");
prehash_set!(sha2_192f, HashFamily::Sha2, "HashSLH-DSA for SLH-DSA-SHA2-192f.");
prehash_set!(sha2_256s, HashFamily::Sha2, "HashSLH-DSA for SLH-DSA-SHA2-256s.");
prehash_set!(sha2_256f, HashFamily::Sha2, "HashSLH-DSA for SLH-DSA-SHA2-256f.");

prehash_set!(shake_128s, HashFamily::Shake, "HashSLH-DSA for SLH-DSA-SHAKE-128s.");
prehash_set!(shake_128f, HashFamily::Shake, "HashSLH-DSA for SLH-DSA-SHAKE-128f.");
prehash_set!(shake_192s, HashFamily::Shake, "HashSLH-DSA for SLH-DSA-SHAKE-192s.");
prehash_set!(shake_192f, HashFamily::Shake, "HashSLH-DSA for SLH-DSA-SHAKE-192f.");
prehash_set!(shake_256s, HashFamily::Shake, "HashSLH-DSA for SLH-DSA-SHAKE-256s.");
prehash_set!(shake_256f, HashFamily::Shake, "HashSLH-DSA for SLH-DSA-SHAKE-256f.");

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keccak_f1600_matches_portable() {
        let mut a = [0u64; 25];
        for (i, lane) in a.iter_mut().enumerate() {
            *lane = (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0xa5a5_5a5a_f0f0_0f0f;
        }
        let mut b = a;
        keccak_f1600(&mut a);
        keccak_f1600_portable(&mut b);
        assert_eq!(a, b);
    }
}
