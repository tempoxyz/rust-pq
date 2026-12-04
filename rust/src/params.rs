//! Parameter sets (FIPS 205, Table 2).
//!
//! One `Params` value describes a parameter set. All six SHA-2 sets use
//! `lg_w = 4`, so the Winternitz parameters are constants.

/// Winternitz parameter, log2. The same for every parameter set of FIPS 205.
pub const LG_W: u32 = 4;
/// Winternitz parameter w = 2^LG_W.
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
/// The fields are private to the crate, so the six constants below are the
/// only values of this type: no other parameter set can be described.
///
/// ```compile_fail
/// // Rows outside FIPS 205 cannot be built.
/// let p = slhdsa::params::Params { n: 16, h: 64, d: 8, hp: 8, a: 14, k: 22, m: 47 };
/// ```
///
/// The functions of the scheme take the hash length `n` twice: as this
/// field, and as the const generic `N` that sizes their arrays. Callers pass
/// the same value: the per-set modules (`sha2_128s` … `shake_256f`) fix both,
/// and the generic functions are public only with the `hazmat` feature.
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

/// The table's entries, for code outside the crate. (Inside it the fields are
/// read directly, as the translated functions do.)
#[cfg(feature = "hazmat")]
impl Params {
    /// Security parameter: hash output length in bytes.
    pub const fn n(&self) -> usize {
        self.n
    }
    /// Total hypertree height.
    pub const fn h(&self) -> u32 {
        self.h
    }
    /// Number of hypertree layers.
    pub const fn d(&self) -> u32 {
        self.d
    }
    /// Height of each XMSS tree (h' = h / d).
    pub const fn hp(&self) -> u32 {
        self.hp
    }
    /// FORS tree height.
    pub const fn a(&self) -> u32 {
        self.a
    }
    /// Number of FORS trees.
    pub const fn k(&self) -> u32 {
        self.k
    }
    /// Message digest length in bytes.
    pub const fn m(&self) -> usize {
        self.m
    }
}

impl Params {
    /// WOTS+ message chains: `len_1 = 2n` when `lg_w = 4`.
    pub fn len1(&self) -> usize {
        2 * self.n
    }

    /// WOTS+ chains in total: `len = len_1 + len_2`.
    pub fn len(&self) -> usize {
        2 * self.n + LEN2
    }

    /// Bytes of the digest used for FORS: ceil(k*a/8).
    pub fn md_bytes(&self) -> usize {
        ((self.k * self.a + 7) / 8) as usize
    }

    /// Bits of the tree index: h - h/d.
    pub fn tree_bits(&self) -> u32 {
        self.h - self.hp
    }

    /// Bytes of the digest used for the tree index: ceil((h - h/d)/8).
    pub fn tree_bytes(&self) -> usize {
        ((self.h - self.hp + 7) / 8) as usize
    }

    /// Bytes of the digest used for the leaf index: ceil(h/(8d)).
    pub fn leaf_bytes(&self) -> usize {
        ((self.hp + 7) / 8) as usize
    }

    /// Bytes of one XMSS signature: (len + h') * n.
    pub fn xmss_sig_bytes(&self) -> usize {
        (self.len() + self.hp as usize) * self.n
    }

    /// Bytes of a FORS signature: k * (1 + a) * n.
    pub fn fors_sig_bytes(&self) -> usize {
        (self.k * (1 + self.a)) as usize * self.n
    }

    /// Bytes of a signature: n + FORS + d XMSS signatures.
    pub fn sig_bytes(&self) -> usize {
        self.n + self.fors_sig_bytes() + self.d as usize * self.xmss_sig_bytes()
    }
}
