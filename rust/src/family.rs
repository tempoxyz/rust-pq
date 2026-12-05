//! The two hash families of FIPS 205.

/// The underlying hash family of an SLH-DSA parameter set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HashFamily {
    /// FIPS 205 §11.2 SHA-2 instantiation (SHA-256 / SHA-512).
    Sha2,
    /// FIPS 205 §11.1 SHAKE instantiation (SHAKE256).
    Shake,
}
