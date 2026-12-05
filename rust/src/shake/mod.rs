//! FIPS 205 §11.1 SHAKE instantiation. The hypertree, XMSS, and public
//! algorithms have the same sources as the SHA-2 family.

// The shared SLH and XMSS sources use these blocks for SHA-2-specific kernels.
macro_rules! sha2_only {
    ($($item:tt)*) => {  };
}

#[cfg(all(feature = "platform-sha2", any(all(target_arch = "aarch64", target_endian = "little"), all(target_arch = "x86_64", target_feature = "sse2"))))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
#[allow(clippy::needless_range_loop, clippy::explicit_counter_loop, clippy::chunks_exact_to_as_chunks, clippy::manual_is_multiple_of, clippy::manual_div_ceil, clippy::unnecessary_sort_by, reason = "kept in the form the pinned translations were extracted from (scripts/check-platform-proof.sh): Aeneas does not translate the iterator adapters or `as_chunks` loops clippy suggests (aeneas-issues/)")]
mod batch;
#[cfg(all(feature = "platform-sha2", any(all(target_arch = "aarch64", target_endian = "little"), all(target_arch = "x86_64", target_feature = "sse2"))))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
#[allow(clippy::needless_range_loop, clippy::explicit_counter_loop, clippy::chunks_exact_to_as_chunks, clippy::manual_is_multiple_of, clippy::manual_div_ceil, clippy::unnecessary_sort_by, reason = "kept in the form the pinned translations were extracted from (scripts/check-platform-proof.sh): Aeneas does not translate the iterator adapters or `as_chunks` loops clippy suggests (aeneas-issues/)")]
mod fors_batch;
pub mod hash;
macro_rules! shake_only {
    ($($item:tt)*) => { $($item)* };
}
mod wots;
mod fors;
#[path = "../xmss.rs"]
mod xmss;
#[path = "../ht.rs"]
mod ht;
#[path = "../slh.rs"]
pub mod slh;
#[path = "../api.rs"]
pub mod api;
#[path = "../adapter.rs"]
pub mod adapter;
