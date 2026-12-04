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
//! # Interface
//!
//! The parameter sets are the types [`Sha2_128s`] … [`Shake256f`], the only
//! implementations of the sealed trait [`ParameterSet`]. [`SigningKey`],
//! [`VerifyingKey`] and [`Signature`] hold byte arrays of their set's
//! lengths; bytes from outside are parsed into them once (`TryFrom<&[u8]>`,
//! which fails on a wrong length), and nothing after that checks a length.
//! The modules `sha2_128s` … `shake_256f` offer the same functions on fixed-size
//! byte arrays. The generic functions, which take a set as a [`params::Params`]
//! value and its hash length as a const generic, and the building blocks of the
//! scheme are public only with the `hazmat` feature.
//!
//! # The `hazmat` feature
//!
//! With `hazmat`, the generic layer is public. Its functions take **unchecked
//! slices**: `N` must equal the set's `n`, and every slice must have the length
//! its documentation gives; otherwise a function panics or computes on the
//! wrong bytes. It is meant for the crates of this workspace (`../compat`,
//! `../metal`, the benchmarks and the tests), which pass arrays of the right
//! lengths. Other code should use the typed interface above.
//!
//! The opt-in `parallel` configuration uses the standard library to share
//! signature work across CPU threads on hosted systems.
//!
//! # The `hw-sha2` feature
//!
//! Off by default. With it on, SHA-256 runs on the ARMv8 SHA-256 instructions
//! and the SHA-512 compression function on the ARMv8.2 SHA-512 instructions,
//! each where the CPU has them (tested separately; AArch64 only so far;
//! elsewhere the feature changes nothing), and the hash chains that make up
//! nearly all of SLH-DSA are computed four at a time. That is two modules,
//! [`sha256`]'s `hw` and [`sha512`]'s `hw`, written in the Aeneas subset like
//! the rest except for small functions that wrap the intrinsics. SHA-512 is
//! used by the sets with n = 24 and 32.
//!
//! `platform-sha2` adds runtime-selected x86 and Arm compression and batched
//! tree kernels, as well as segmented hashing of long messages. These paths
//! are differentially tested. The proofs cover the default and `hw-sha2` builds.
#![cfg_attr(not(feature = "hw-sha2"), forbid(unsafe_code))]
#![cfg_attr(feature = "hw-sha2", deny(unsafe_code))]
// Without `hazmat`, the generic layer is reached only through the per-set modules,
// and parts of it (the adapter's functions, for `../compat`) not at all.
#![cfg_attr(not(feature = "hazmat"), allow(dead_code, unused_imports))]
#![no_std]

extern crate alloc;
// Where the target does not guarantee the SHA-256 or the SHA-512 instructions,
// the feature tests of the `hw-sha2` backends ask the operating system, through `std`.
#[cfg(any(
    test,
    all(feature = "parallel", not(target_os = "none")),
    all(
        feature = "hw-sha2",
        target_arch = "aarch64",
        not(target_os = "none"),
        not(all(target_feature = "neon", target_feature = "sha2"))
    ),
    all(
        feature = "hw-sha2",
        target_arch = "aarch64",
        not(target_os = "none"),
        not(all(target_feature = "neon", target_feature = "sha3"))
    )
))]
extern crate std;

// The shared SLH and XMSS sources use these blocks for SHA-2-specific kernels.
macro_rules! sha2_only {
    ($($item:tt)*) => { $($item)* };
}

macro_rules! shake_only {
    ($($item:tt)*) => {};
}

// Items whose correct use depends on the caller: the functions generic over a
// parameter set, which take the set as a `Params` value and its hash length as
// the const generic `N` (the two must agree), and the building blocks of the
// scheme, which take slices whose lengths their callers guarantee. They are
// public only with the `hazmat` feature; otherwise the crate's interface is
// the per-set modules, whose types fix every length.
#[cfg(feature = "hazmat")]
macro_rules! hazmat {
    ($(#[$m:meta])* mod $name:ident;) => { $(#[$m])* pub mod $name; };
    ($(#[$m:meta])* fn $($rest:tt)*) => { $(#[$m])* pub fn $($rest)* };
}
#[cfg(not(feature = "hazmat"))]
macro_rules! hazmat {
    ($(#[$m:meta])* mod $name:ident;) => { $(#[$m])* pub(crate) mod $name; };
    ($(#[$m:meta])* fn $($rest:tt)*) => { $(#[$m])* pub(crate) fn $($rest)* };
}

hazmat! { mod adapter; }
hazmat! { mod address; }
hazmat! { mod api; }
#[cfg(all(feature = "parallel", not(target_os = "none")))]
pub mod batch_api;
pub mod encoding;
hazmat! { mod fors; }
hazmat! { mod hash; }
hazmat! { mod ht; }
pub mod params;
#[cfg(all(feature = "parallel", not(target_os = "none")))]
pub(crate) mod pool;
pub mod sets;
pub mod sha256;
pub mod sha512;
pub mod shake;
pub mod shake256;
hazmat! { mod slh; }
pub mod typed;
hazmat! { mod util; }
hazmat! { mod wots; }
hazmat! { mod xmss; }
#[cfg(feature = "platform-sha2")]
pub mod cache;
#[cfg(feature = "platform-sha2")]
pub mod prehash;

#[cfg(feature = "platform-sha2")]
pub use cache::{HashFamily, TopTreeCache};
#[cfg(feature = "platform-sha2")]
pub use prehash::PreHash;

pub use sets::{sha2_128f, sha2_128s, sha2_192f, sha2_192s, sha2_256f, sha2_256s};

pub use sets::{shake_128f, shake_128s, shake_192f, shake_192s, shake_256f, shake_256s};

pub use typed::{
    LengthError, ParameterSet, Sha2_128f, Sha2_128s, Sha2_192f, Sha2_192s, Sha2_256f, Sha2_256s, Shake128f, Shake128s,
    Shake192f, Shake192s, Shake256f, Shake256s, Signature, SigningKey, VerifyingKey,
};
