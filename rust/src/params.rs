//! Parameter sets (FIPS 205, Table 2) and compile-time parameter invariants.
//!
//! One `Params` value describes a parameter set. All six SHA-2 sets use
//! `lg_w = 4`, so the Winternitz parameters are constants.
//!
//! [`Params`] fields are crate-private so callers can only pass the audited
//! FIPS 205 constants (`SHA2_128S`..`SHA2_256F`):
//!
//! ```compile_fail,E0451
//! use slhdsa::params::Params;
//! let _bad = Params { n: 17, h: 0, d: 0, hp: 0, a: 0, k: 0, m: 0 };
//! ```
//!
//! Generic entry points require `SecurityParam<N>: ValidSecurityParam`,
//! rejecting any security parameter outside `{16, 24, 32}` at type-check time:
//!
//! ```compile_fail,E0277
//! use slhdsa::params::SHA2_128S;
//! let mut sk = [0u8; 68];
//! let mut pk = [0u8; 34];
//! slhdsa::api::keygen::<17>(&SHA2_128S, &[0u8; 51], &mut sk, &mut pk);
//! ```
//!
//! Both [`ValidSecurityParam`] and [`ParameterSet`] are sealed:
//!
//! ```compile_fail,E0277
//! use slhdsa::params::{SecurityParam, ValidSecurityParam};
//! impl ValidSecurityParam for SecurityParam<17> {}
//! ```

mod sealed {
    pub trait Sealed {}
}

pub(crate) use sealed::Sealed;

/// Type-level witness for the FIPS 205 security parameter `N` in bytes.
///
/// [`ValidSecurityParam`] is implemented only for `SecurityParam<16>`,
/// `SecurityParam<24>`, and `SecurityParam<32>` and is sealed.
pub struct SecurityParam<const N: usize>;

/// Sealed marker trait implemented exclusively for valid FIPS 205 security
/// parameters (`N ∈ {16, 24, 32}`).
pub trait ValidSecurityParam: sealed::Sealed {}

impl sealed::Sealed for SecurityParam<16> {}
impl sealed::Sealed for SecurityParam<24> {}
impl sealed::Sealed for SecurityParam<32> {}
impl ValidSecurityParam for SecurityParam<16> {}
impl ValidSecurityParam for SecurityParam<24> {}
impl ValidSecurityParam for SecurityParam<32> {}

/// Sealed trait binding a FIPS 205 parameter set's constants and fixed-size
/// key/seed/randomness array types together at compile time.
pub trait ParameterSet: sealed::Sealed {
    /// Underlying FIPS 205 Table 2 parameters.
    const PARAMS: Params;
    /// Security parameter `n` in bytes (`16`, `24`, or `32`).
    const N: usize;
    /// Public key length in bytes (`2n`).
    const PK_BYTES: usize;
    /// Secret key length in bytes (`4n`).
    const SK_BYTES: usize;
    /// Keygen seed length in bytes (`3n`).
    const SEED_BYTES: usize;
    /// Signature length in bytes.
    const SIG_BYTES: usize;
    /// PKCS#8 DER encoding length in bytes.
    const PKCS8_BYTES: usize;
    /// SPKI DER encoding length in bytes.
    const SPKI_BYTES: usize;
    /// Fixed-size secret key byte array (`[u8; 4n]`).
    type Sk;
    /// Fixed-size public key byte array (`[u8; 2n]`).
    type Pk;
    /// Fixed-size keygen seed byte array (`[u8; 3n]`).
    type Seed;
    /// Fixed-size randomness byte array (`[u8; n]`).
    type Rand;
}

/// Winternitz parameter, log2. The same for every parameter set of FIPS 205.
pub const LG_W: u32 = 4;
/// Winternitz parameter w = 2^`LG_W`.
pub const W: u32 = 16;
/// WOTS+ checksum chains (FIPS 205 §5: `len_2 = 3` when `lg_w = 4`).
pub const LEN2: usize = 3;
/// The largest `len` of the six sets (n = 32): the size of the WOTS+ block
/// arrays, of which the first `len = 2n + 3` are used.
pub const LEN_MAX: usize = 67;
/// The largest `k` of the six sets (SHA2-256f): the size of the arrays that
/// hold one value per FORS tree.
pub const K_MAX: usize = 35;

/// A row of FIPS 205 Table 2.
///
/// Fields are crate-private so external callers cannot forge invalid parameter
/// combinations; use the audited constants (`SHA2_128S`..`SHA2_256F`) and the
/// `const fn` accessors below.
pub struct Params {
    /// Security parameter: hash output length in bytes.
    pub(crate) n: usize,
    /// Total hypertree height.
    pub(crate) h: u32,
    /// Number of hypertree layers.
    pub(crate) d: u32,
    /// Height of each XMSS tree (h' = h / d).
    pub(crate) hp: u32,
    /// FORS tree height.
    pub(crate) a: u32,
    /// Number of FORS trees.
    pub(crate) k: u32,
    /// Message digest length in bytes.
    pub(crate) m: usize,
}

pub const SHA2_128S: Params = Params { n: 16, h: 63, d: 7, hp: 9, a: 12, k: 14, m: 30 };
pub const SHA2_128F: Params = Params { n: 16, h: 66, d: 22, hp: 3, a: 6, k: 33, m: 34 };
pub const SHA2_192S: Params = Params { n: 24, h: 63, d: 7, hp: 9, a: 14, k: 17, m: 39 };
pub const SHA2_192F: Params = Params { n: 24, h: 66, d: 22, hp: 3, a: 8, k: 33, m: 42 };
pub const SHA2_256S: Params = Params { n: 32, h: 64, d: 8, hp: 8, a: 14, k: 22, m: 47 };
pub const SHA2_256F: Params = Params { n: 32, h: 68, d: 17, hp: 4, a: 9, k: 35, m: 49 };

impl Params {
    /// Security parameter: hash output length in bytes.
    #[must_use]
    pub const fn n(&self) -> usize {
        self.n
    }

    /// Total hypertree height.
    #[must_use]
    pub const fn h(&self) -> u32 {
        self.h
    }

    /// Number of hypertree layers.
    #[must_use]
    pub const fn d(&self) -> u32 {
        self.d
    }

    /// Height of each XMSS tree (h' = h / d).
    #[must_use]
    pub const fn hp(&self) -> u32 {
        self.hp
    }

    /// FORS tree height.
    #[must_use]
    pub const fn a(&self) -> u32 {
        self.a
    }

    /// Number of FORS trees.
    #[must_use]
    pub const fn k(&self) -> u32 {
        self.k
    }

    /// Message digest length in bytes.
    #[must_use]
    pub const fn m(&self) -> usize {
        self.m
    }

    /// Public key length in bytes (`2n`).
    #[must_use]
    pub const fn pk_bytes(&self) -> usize {
        2 * self.n
    }

    /// Secret key length in bytes (`4n`).
    #[must_use]
    pub const fn sk_bytes(&self) -> usize {
        4 * self.n
    }

    /// Keygen seed length in bytes (`3n`).
    #[must_use]
    pub const fn seed_bytes(&self) -> usize {
        3 * self.n
    }

    /// WOTS+ message chains: `len_1 = 2n` when `lg_w = 4`.
    #[must_use]
    pub const fn len1(&self) -> usize {
        2 * self.n
    }

    /// WOTS+ chains in total: `len = len_1 + len_2`.
    #[must_use]
    #[allow(clippy::len_without_is_empty)]
    pub const fn len(&self) -> usize {
        2 * self.n + LEN2
    }

    /// Bytes of the digest used for FORS: ceil(k*a/8).
    #[must_use]
    pub const fn md_bytes(&self) -> usize {
        (self.k as usize * self.a as usize).div_ceil(8)
    }

    /// Bits of the tree index: h - h/d.
    #[must_use]
    pub const fn tree_bits(&self) -> u32 {
        self.h - self.hp
    }

    /// Bytes of the digest used for the tree index: ceil((h - h/d)/8).
    #[must_use]
    pub const fn tree_bytes(&self) -> usize {
        ((self.h - self.hp) as usize).div_ceil(8)
    }

    /// Bytes of the digest used for the leaf index: ceil(h/(8d)).
    #[must_use]
    pub const fn leaf_bytes(&self) -> usize {
        (self.hp as usize).div_ceil(8)
    }

    /// Bytes of one XMSS signature: (len + h') * n.
    #[must_use]
    pub const fn xmss_sig_bytes(&self) -> usize {
        (self.len() + self.hp as usize) * self.n
    }

    /// Bytes of a FORS signature: k * (1 + a) * n.
    #[must_use]
    pub const fn fors_sig_bytes(&self) -> usize {
        (self.k as usize) * (self.a as usize + 1) * self.n
    }

    /// Bytes of a signature: n + FORS + d XMSS signatures.
    #[must_use]
    pub const fn sig_bytes(&self) -> usize {
        self.n + self.fors_sig_bytes() + (self.d as usize) * self.xmss_sig_bytes()
    }
}
