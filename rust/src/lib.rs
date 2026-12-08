//! SLH-DSA with SHA-2 and SHAKE256 as specified in FIPS 205, for all twelve sets
//! at the 128s, 128f, 192s, 192f, 256s, and 256f parameter sizes.
//!
//! The code is deliberately plain: no `unsafe` (outside the opt-in hardware
//! backend), no traits, no iterators, no closures, and no use of the standard
//! library beyond an allocator (`no_std`). It is written to be translated to
//! Lean by Aeneas and proven equivalent to a Lean transcription of FIPS 205.
//!
//! Each hash family serves six parameter sets. Its functions take the parameter
//! set as a value, `p: &params::Params`, and the hash length `n` also as a
//! const generic `N`, which sizes the arrays that hold hash values; the two
//! must agree. The `sha2_*` and `shake_*` modules instantiate the corresponding family
//! at each parameter set, with fixed-size key types and the names of the
//! single-set crate: `sha2_128s::api::keygen`, `sha2_128s::slh_sign_internal`,
//! `sha2_128s::encoding::pkcs8_encode`, ….
//!
//! The opt-in `parallel` configuration uses the standard library to share
//! signature work across CPU threads on hosted systems.
//!
//! # The `hw-sha2` feature
//!
//! Off by default. With it on, SHA-256 runs on the `ARMv8` SHA-256 instructions
//! and the SHA-512 compression function on the `ARMv8.2` SHA-512 instructions,
//! each where the CPU has them (tested separately; `AArch64` only so far;
//! elsewhere the feature changes nothing), and the hash chains that make up
//! nearly all of SLH-DSA are computed four at a time. That is two modules,
//! `sha256`'s `hw` and `sha512`'s `hw`, written in the Aeneas subset like
//! the rest except for small functions that wrap the intrinsics. SHA-512 is
//! used by the sets with n = 24 and 32.
//!
//! `platform-sha2` adds runtime-selected x86 and Arm compression and batched
//! tree kernels, as well as segmented hashing of long messages. These paths
//! are differentially tested. The proofs cover the default and `hw-sha2` builds.
#![cfg_attr(not(any(feature = "hw-sha2", feature = "threads")), forbid(unsafe_code))]
#![cfg_attr(any(feature = "hw-sha2", feature = "threads"), deny(unsafe_code))]
#![no_std]

extern crate alloc;
// Hosted builds with `std` (including `threads`/`parallel`) or runtime AArch64
// `hw-sha2` feature probes link `std`.
#[cfg(any(
    test,
    all(feature = "std", not(target_os = "none")),
    all(feature = "ct-declassify", not(target_os = "none")),
    all(
        feature = "hw-sha2",
        target_arch = "aarch64",
        not(target_os = "none"),
        not(all(target_feature = "neon", target_feature = "sha2", target_feature = "sha3"))
    )
))]
extern crate std;

// Public only with `hazmat`: unchecked slice lengths and FIPS 205's internal
// functions.
macro_rules! hazmat_mod {
    ($($(#[$m:meta])* $name:ident;)*) => {$(
        $(#[$m])*
        #[cfg(feature = "hazmat")]
        pub mod $name;
        $(#[$m])*
        #[cfg(not(feature = "hazmat"))]
        #[allow(dead_code)]
        pub(crate) mod $name;
    )*};
}

pub mod adapter;
pub mod params;
pub mod sets;

/// The adapter of the SHAKE sets (the SHA-2 sets use [`adapter`]).
pub mod shake_family {
    pub use crate::shake::adapter;
}

#[cfg(feature = "simd")]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
pub(crate) mod backend;

hazmat_mod! {
    address;
    api;
    encoding;
    fors;
    hash;
    ht;
    sha256;
    sha512;
    shake;
    shake256;
    slh;
    util;
    wots;
    xmss;
}

#[cfg(all(feature = "threads", not(target_os = "none")))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in module not yet converted to the strict lint set; see rust/Cargo.toml [lints]")]
pub mod batch_api;
#[cfg(all(feature = "ct-declassify", not(target_os = "none")))]
#[doc(hidden)]
pub mod ct_declassify {
    use std::sync::OnceLock;

    static HOOK: OnceLock<fn(&[u8])> = OnceLock::new();

    /// Register a callback invoked on mathematically public signature outputs
    /// (`R`, `PK.fors`, intermediate XMSS roots) during dynamic taint testing.
    pub fn set_hook(f: fn(&[u8])) {
        let _ = HOOK.set(f);
    }

    #[inline]
    pub(crate) fn public(bytes: &[u8]) {
        if let Some(f) = HOOK.get() {
            f(bytes);
        }
    }
}
#[cfg(all(feature = "threads", not(target_os = "none")))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
pub(crate) mod pool;
#[cfg(feature = "cache")]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in module not yet converted to the strict lint set; see rust/Cargo.toml [lints]")]
pub mod cache;
#[cfg(feature = "prehash")]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in module not yet converted to the strict lint set; see rust/Cargo.toml [lints]")]
pub mod prehash;
pub(crate) mod family;

#[cfg(feature = "cache")]
pub use cache::TopTreeCache;
#[cfg(any(feature = "cache", feature = "prehash"))]
pub use family::HashFamily;
#[cfg(feature = "prehash")]
pub use prehash::PreHash;

pub use sets::{sha2_128f, sha2_128s, sha2_192f, sha2_192s, sha2_256f, sha2_256s};

pub use sets::{shake_128f, shake_128s, shake_192f, shake_192s, shake_256f, shake_256s};
