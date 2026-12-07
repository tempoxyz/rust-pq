//! `fors_node` (FIPS 205, Algorithm 15) computes the node at height `z` and
//! index `i` when its leaves and the index one past its last leaf are 32-bit
//! tree indices, `(i + 1) · 2^z <= 2^32 - 1`, and panics otherwise. Both sides
//! of that limit are checked across `N ∈ {16, 24, 32}` (all six SHA-2
//! parameter sets; SHAKE sets have their own FORS module).
#![allow(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap,
    reason = "test and benchmark code: a panic is a failure report, and every input is fixed"
)]

use proptest::prelude::*;
use slhdsa::address::{Adrs, FORS_TREE};
use slhdsa::fors::{fors_node, fors_sk_gen};
use slhdsa::hash::{seed_ctx, thash_short};
use slhdsa::params::Params;
use slhdsa::xmss::hash2;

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

fn call_fors_node<const N: usize>(i: u32, z: u32) {
    let sk_seed = [0x5au8; N];
    let seed = seed_ctx::<N>(&[0x11u8; N]);
    let _ = fors_node::<N>(&sk_seed, i, z, &seed, Adrs::new());
}

macro_rules! panic_bounds_for_n {
    ($mod_name:ident, $n:expr) => {
        mod $mod_name {
            use super::*;
            const N: usize = $n;

            #[test]
            #[should_panic(expected = "fors_node: leaf indices fit in u32")]
            fn rejects_leaf_index_u32_max() {
                call_fors_node::<N>(u32::MAX, 0);
            }

            #[test]
            #[should_panic(expected = "fors_node: leaf indices fit in u32")]
            fn rejects_height_1_past_limit() {
                call_fors_node::<N>(last_index(1) + 1, 1);
            }

            #[test]
            #[should_panic(expected = "fors_node: leaf indices fit in u32")]
            fn rejects_batch_height_7_past_limit() {
                call_fors_node::<N>(last_index(7) + 1, 7);
            }

            #[test]
            #[should_panic(expected = "fors_node: leaf indices fit in u32")]
            fn rejects_recursive_height_8_past_limit() {
                call_fors_node::<N>(last_index(8) + 1, 8);
            }

            #[test]
            #[should_panic(expected = "fors_node: leaf indices fit in u32")]
            fn rejects_height_31_index_1() {
                call_fors_node::<N>(1, 31);
            }

            #[test]
            #[should_panic(expected = "fors_node: leaf indices fit in u32")]
            fn rejects_height_32() {
                call_fors_node::<N>(0, 32);
            }

            #[test]
            #[should_panic(expected = "fors_node: leaf indices fit in u32")]
            fn rejects_height_u32_max() {
                call_fors_node::<N>(0, u32::MAX);
            }
        }
    };
}

mod panics_past_the_u32_leaf_range {
    use super::*;
    panic_bounds_for_n!(n16, 16);
    panic_bounds_for_n!(n24, 24);
    panic_bounds_for_n!(n32, 32);
}

fn fors_leaf_oracle<const N: usize>(sk_seed: &[u8; N], seed: &slhdsa::hash::Seed<N>, adrs: Adrs, idx: u32) -> [u8; N] {
    let sk = fors_sk_gen::<N>(sk_seed, seed, adrs, idx);
    let leaf_adrs = adrs.with_type(FORS_TREE).with_keypair(adrs.keypair).with_word2(0).with_word3(idx);
    thash_short::<N>(seed, &leaf_adrs, &sk)
}

/// Up to the limit, a node is `H` of its two children, and a leaf is computed.
fn computes_nodes_up_to_the_u32_leaf_range<const N: usize>(p: &Params) {
    let sk_seed = [0x5au8; N];
    let seed = seed_ctx::<N>(&[0x11u8; N]);
    let adrs = Adrs::new().with_type(FORS_TREE).with_keypair(3);
    for z in 0..=COMPUTED_HEIGHTS {
        let last = last_index(z);
        for i in [last - 2, last - 1, last] {
            let node = fors_node::<N>(&sk_seed, i, z, &seed, adrs);
            if z == 0 {
                assert_eq!(node, fors_leaf_oracle::<N>(&sk_seed, &seed, adrs, i), "leaf i = {i}");
            } else {
                let l = fors_node::<N>(&sk_seed, 2 * i, z - 1, &seed, adrs);
                let r = fors_node::<N>(&sk_seed, 2 * i + 1, z - 1, &seed, adrs);
                let want = hash2::<N>(&seed, &adrs.with_word2(z).with_word3(i), &l, &r);
                assert_eq!(node, want, "i = {i}, z = {z}");
            }
        }
    }
    // The largest valid index at the set's FORS tree height `a`.
    let top_i = last_index(p.a());
    let top = fors_node::<N>(&sk_seed, top_i, p.a(), &seed, adrs);
    let l = fors_node::<N>(&sk_seed, 2 * top_i, p.a() - 1, &seed, adrs);
    let r = fors_node::<N>(&sk_seed, 2 * top_i + 1, p.a() - 1, &seed, adrs);
    assert_eq!(top, hash2::<N>(&seed, &adrs.with_word2(p.a()).with_word3(top_i), &l, &r));
}
test_parameter_sets!(computes_nodes_up_to_the_u32_leaf_range);

fn prop_check_fors_node<const N: usize>(
    sk_seed: [u8; N],
    pk_seed: [u8; N],
    layer: u32,
    tree: u64,
    keypair: u32,
    z: u32,
    raw_i: u32,
) -> Result<(), TestCaseError> {
    let seed = seed_ctx::<N>(&pk_seed);
    let adrs = Adrs::new()
        .with_layer(layer)
        .with_tree(tree)
        .with_type(FORS_TREE)
        .with_keypair(keypair);
    let i = raw_i % (last_index(z) + 1);
    let node = fors_node::<N>(&sk_seed, i, z, &seed, adrs);
    if z == 0 {
        prop_assert_eq!(node, fors_leaf_oracle::<N>(&sk_seed, &seed, adrs, i));
    } else {
        let l = fors_node::<N>(&sk_seed, 2 * i, z - 1, &seed, adrs);
        let r = fors_node::<N>(&sk_seed, 2 * i + 1, z - 1, &seed, adrs);
        let want = hash2::<N>(&seed, &adrs.with_word2(z).with_word3(i), &l, &r);
        prop_assert_eq!(node, want);
    }
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn fors_node_arbitrary_adrs_and_index_match_definition(
        sk in prop::array::uniform32(any::<u8>()),
        pk in prop::array::uniform32(any::<u8>()),
        layer in any::<u32>(),
        tree in any::<u64>(),
        keypair in any::<u32>(),
        z in 0u32..=8,
        raw_i in any::<u32>(),
    ) {
        prop_check_fors_node::<16>(
            sk[..16].try_into().unwrap(),
            pk[..16].try_into().unwrap(),
            layer, tree, keypair, z, raw_i,
        )?;
        prop_check_fors_node::<24>(
            sk[..24].try_into().unwrap(),
            pk[..24].try_into().unwrap(),
            layer, tree, keypair, z, raw_i,
        )?;
        prop_check_fors_node::<32>(sk, pk, layer, tree, keypair, z, raw_i)?;
    }
}
