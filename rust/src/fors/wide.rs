//! Compute the leaves and reduce one FORS subtree in place.
use super::*;

pub(crate) fn subtree<const N: usize>(
    sk_seed: &[u8; N],
    index: u32,
    height: u32,
    seed: &Seed<N>,
    adrs: Adrs,
) -> [u8; N] {
    let n = 1usize << height;
    let mut nodes = [[0u8; N]; BATCH];
    let start_level = if N == 16 && (4..=7).contains(&height) {
        let mut sk16 = [0u8; 16];
        sk16.copy_from_slice(&sk_seed[..16]);
        let mut out16 = [[0u8; 16]; 16];
        crate::sha256::x86::fors_subtree_16(&seed.state, &sk16, adrs, index, height, &mut out16);
        for (dst, src) in nodes.iter_mut().take(16).zip(out16.iter()) {
            dst[..16].copy_from_slice(src);
        }
        height - 3
    } else {
        crate::sha256::x86::fors_leaves(&seed.state, sk_seed, adrs, index << height, &mut nodes[..n]);
        1
    };
    for level in start_level..=height {
        let first = index << (height - level);
        let address = adrs.with_word2(level);
        let count = n >> level;
        let done = if N == 16 {
            crate::sha256::x86::fors_parents(&seed.state, address, first, &mut nodes, count)
        } else {
            crate::sha512::parents::parents(&seed.state512, address, first, &mut nodes, count)
        };
        for j in done..count {
            nodes[j] = thash_pair(
                seed,
                &address.with_word3(first + j as u32),
                &nodes[2 * j],
                &nodes[2 * j + 1],
            );
        }
    }
    nodes[0]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::address::FORS_TREE;
    use crate::hash::{seed_ctx, thash_pair, thash_short};

    fn ref_fors_node<const N: usize>(
        sk_seed: &[u8; N],
        i: u32,
        z: u32,
        seed: &Seed<N>,
        adrs: Adrs,
    ) -> [u8; N] {
        if z == 0 {
            let sk = crate::fors::fors_sk_gen(sk_seed, seed, adrs, i);
            thash_short(seed, &adrs.with_word2(0).with_word3(i), &sk)
        } else {
            let l = ref_fors_node(sk_seed, 2 * i, z - 1, seed, adrs);
            let r = ref_fors_node(sk_seed, 2 * i + 1, z - 1, seed, adrs);
            thash_pair(seed, &adrs.with_word2(z).with_word3(i), &l, &r)
        }
    }

    #[test]
    fn x86_fors_subtree_16_matches_reference() {
        if !crate::sha256::x86::avx512_available() {
            return;
        }
        let sk: [u8; 16] = core::array::from_fn(|i| (i * 23 + 5) as u8);
        let seed = seed_ctx(&core::array::from_fn(|i| (i * 11 + 7) as u8));
        let adrs = Adrs::new()
            .with_layer(0)
            .with_tree(0xabcdef0123456789)
            .with_type(FORS_TREE)
            .with_keypair(42);
        for height in 4..=7u32 {
            let boundary = 0x10000u32 >> height;
            let indices = [
                0u32,
                5,
                boundary.saturating_sub(1),
                boundary,
                boundary + 1,
                0x1234,
            ];
            for index in indices {
                // Direct 16-node output check for fors_subtree_16.
                let mut out16 = [[0u8; 16]; 16];
                crate::sha256::x86::fors_subtree_16(
                    &seed.state,
                    &sk,
                    adrs,
                    index,
                    height,
                    &mut out16,
                );
                let out_level = height - 4;
                let first_node = index << 4;
                for (lane, node) in out16.iter().enumerate() {
                    let expected =
                        ref_fors_node(&sk, first_node + lane as u32, out_level, &seed, adrs);
                    assert_eq!(
                        *node, expected,
                        "fors_subtree_16 mismatch at height={height} index={index:#x} lane={lane}"
                    );
                }
                // End-to-end subtree root check.
                assert_eq!(
                    subtree(&sk, index, height, &seed, adrs),
                    ref_fors_node(&sk, index, height, &seed, adrs),
                    "wide::subtree mismatch at height={height} index={index:#x}"
                );
            }
        }
    }
}
