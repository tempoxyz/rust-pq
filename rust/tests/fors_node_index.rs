//! `fors_node` (FIPS 205, Algorithm 15) computes the node at height `z` and
//! index `i` when its leaves and the index one past its last leaf are 32-bit
//! tree indices, `(i + 1) · 2^z <= 2^32 - 1`, and panics otherwise. Both sides of
//! that limit are checked for every height, on each SHA-2 parameter set (the
//! SHAKE sets have their own FORS module).

use slhdsa::address::Adrs;
use slhdsa::fors::fors_node;
use slhdsa::hash::seed_ctx;
use slhdsa::params::Params;
use slhdsa::xmss::hash2;
use std::panic::{catch_unwind, AssertUnwindSafe};

/// Stamps one `#[test]` per SHA-2 parameter set that calls `super::$check`.
macro_rules! gen_test {
    ($check:ident, $set:ident) => {
        #[test]
        fn $set() {
            super::$check::<{ slhdsa::$set::params::N }>(&slhdsa::$set::params::PARAMS);
        }
    };
}

macro_rules! test_parameter_sets {
    ($check:ident) => {
        mod $check {
            gen_test!($check, sha2_128s);
            gen_test!($check, sha2_128f);
            gen_test!($check, sha2_192s);
            gen_test!($check, sha2_192f);
            gen_test!($check, sha2_256s);
            gen_test!($check, sha2_256f);
        }
    };
}

/// The largest index `i` with `(i + 1) · 2^z <= u32::MAX`, for `z < 32`.
fn last_index(z: u32) -> u32 {
    ((1u64 << (32 - z)) - 2) as u32
}

/// Heights at which nodes on the accepted side of the limit are computed
/// (a node at height `z` costs `2^z` leaves). They cover the batched heights
/// (up to 7) and the recursive ones above.
const COMPUTED_HEIGHTS: u32 = 10;

/// `true` if `fors_node(i, z)` panicked with its index assertion (and not, say,
/// with an arithmetic overflow).
fn rejects<const N: usize>(i: u32, z: u32) -> bool {
    let sk_seed = [0x5au8; N];
    let seed = seed_ctx::<N>(&[0x11u8; N]);
    match catch_unwind(AssertUnwindSafe(|| fors_node::<N>(&sk_seed, i, z, &seed, Adrs::new()))) {
        Ok(_) => false,
        Err(e) => e
            .downcast_ref::<&str>()
            .map(|s| s.to_string())
            .or_else(|| e.downcast_ref::<String>().cloned())
            .is_some_and(|m| m.starts_with("assertion failed")),
    }
}

fn panics_past_the_u32_leaf_range<const N: usize>(_p: &Params) {
    for z in 0..32 {
        let last = last_index(z);
        for i in [last + 1, last.saturating_add(2), u32::MAX - 1, u32::MAX] {
            if i > last {
                assert!(rejects::<N>(i, z), "i = {i}, z = {z}");
            }
        }
    }
    for z in [32, 33, 63, 64, u32::MAX] {
        for i in [0, 1, u32::MAX] {
            assert!(rejects::<N>(i, z), "i = {i}, z = {z}");
        }
    }
}
test_parameter_sets!(panics_past_the_u32_leaf_range);

/// Up to the limit, a node is `H` of its two children, and a leaf is computed.
fn computes_nodes_up_to_the_u32_leaf_range<const N: usize>(p: &Params) {
    let sk_seed = [0x5au8; N];
    let seed = seed_ctx::<N>(&[0x11u8; N]);
    let adrs = Adrs::new().with_keypair(3);
    for z in 0..=COMPUTED_HEIGHTS {
        let last = last_index(z);
        for i in [last - 2, last - 1, last] {
            let node = fors_node::<N>(&sk_seed, i, z, &seed, adrs);
            if z > 0 {
                let l = fors_node::<N>(&sk_seed, 2 * i, z - 1, &seed, adrs);
                let r = fors_node::<N>(&sk_seed, 2 * i + 1, z - 1, &seed, adrs);
                let want = hash2::<N>(&seed, &adrs.with_word2(z).with_word3(i), &l, &r);
                assert_eq!(node, want, "i = {i}, z = {z}");
            }
        }
    }
    // The largest valid index at the set's FORS tree height `a`.
    let _ = fors_node::<N>(&sk_seed, last_index(p.a), p.a, &seed, adrs);
}
test_parameter_sets!(computes_nodes_up_to_the_u32_leaf_range);
