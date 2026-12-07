//! Fused Armv8 SHA-256 FORS leaf generation, subtree reduction, and verification.
use super::*;
use crate::sha256::arm_wide;

/// Compute the FORS subtree root at `(index, height)` (`height <= BATCH_HEIGHT`)
/// using fused 4-lane PRF + `F` leaf generation and batched parent hashing.
pub(crate) fn subtree<const N: usize>(
    sk_seed: &[u8; N],
    index: u32,
    height: u32,
    seed: &Seed<N>,
    adrs: Adrs,
) -> [u8; N] {
    let n = 1usize << height;
    if N == 16 {
        let mut sk16 = [0u8; 16];
        sk16.copy_from_slice(sk_seed);
        let mut nodes = [[0u8; 16]; BATCH];
        arm_wide::fors_leaves::<16>(&seed.state, &sk16, adrs, index << height, &mut nodes[..n]);
        for level in 1..=height {
            let first = index << (height - level);
            let adr = adrs.with_word2(level);
            arm_wide::parents_16(&seed.state, adr, first, &mut nodes, n >> level);
        }
        let mut out = [0u8; N];
        out.copy_from_slice(&nodes[0]);
        out
    } else {
        let mut nodes = [[0u8; N]; BATCH];
        arm_wide::fors_leaves::<N>(&seed.state, sk_seed, adrs, index << height, &mut nodes[..n]);
        for level in 1..=height {
            let first = index << (height - level);
            let adr = adrs.with_word2(level);
            let count = n >> level;
            let done = crate::sha512::paired::parents_batch(&seed.state512, adr, first, &mut nodes, count);
            for j in done..count {
                nodes[j] = thash_pair(
                    seed,
                    &adr.with_word3(first + j as u32),
                    &nodes[2 * j],
                    &nodes[2 * j + 1],
                );
            }
        }
        nodes[0]
    }
}

/// Decode `k` `a`-bit big-endian indices from `md` directly onto the stack.
#[inline]
fn base_2b_stack(md: &[u8], b: u32, out_len: usize) -> [u32; K_MAX] {
    let mut out = [0u32; K_MAX];
    let mut inp = 0usize;
    let mut bits: u32 = 0;
    let mut total: u32 = 0;
    let mask = (1u32 << b) - 1;
    let mut i = 0usize;
    while i < out_len {
        while bits < b {
            total = (total << 8) + md[inp] as u32;
            inp += 1;
            bits += 8;
        }
        bits -= b;
        out[i] = (total >> bits) & mask;
        i += 1;
    }
    out
}

/// Armv8 accelerated `fors_pkFromSig` with zero heap allocations and 4-lane
/// lockstep SHA-256 leaves & paths (N = 16) / paired SHA-512 paths (N = 24, 32).
pub(crate) fn pk_from_sig<const N: usize>(
    p: &Params,
    sig: &[u8],
    md: &[u8],
    seed: &Seed<N>,
    adrs: Adrs,
) -> [u8; N] {
    let a = p.a;
    let k = p.k as usize;
    let raw = base_2b_stack(md, a, k);
    let mut idx = [0u32; K_MAX];
    for i in 0..k {
        idx[i] = ((i as u32) << a) + raw[i];
    }

    let pk_adrs = adrs.with_type(FORS_ROOTS).with_keypair(adrs.keypair);
    if N == 16 {
        let mut vals = [[0u8; 16]; K_MAX];
        arm_wide::fors_verify_leaves::<16>(&seed.state, adrs, sig, &idx[..k], &mut vals[..k], a as usize);
        for h in 0..a as usize {
            arm_wide::fors_path_level_16(&seed.state, adrs, sig, &mut idx[..k], &mut vals[..k], a as usize, h);
        }
        // Stack-allocated T_k (max k=33 for N=16 -> 22 + 33*16 = 550 bytes <= 576 bytes).
        let mut buf = [0u8; 640];
        let size = 22 + k * 16;
        buf[..22].copy_from_slice(&pk_adrs.compress());
        for i in 0..k {
            buf[22 + 16 * i..22 + 16 * (i + 1)].copy_from_slice(&vals[i]);
        }
        buf[size] = 0x80;
        let total = (size + 9).div_ceil(64) * 64;
        buf[total - 2..total].copy_from_slice(&(((64 + size) * 8) as u16).to_be_bytes());
        let d = arm_wide::compress_multi_1(&seed.state, &buf[..total]);
        let mut out = [0u8; N];
        out.copy_from_slice(&d);
        out
    } else {
        let mut vals = [[0u8; N]; K_MAX];
        arm_wide::fors_verify_leaves::<N>(&seed.state, adrs, sig, &idx[..k], &mut vals[..k], a as usize);
        for h in 0..a as usize {
            let adr = adrs.with_word2(h as u32 + 1);
            let done = crate::sha512::paired::path_parents_batch(
                &seed.state512,
                adr,
                &mut vals[..k],
                &mut idx[..k],
                sig,
                a as usize,
                h,
            );
            for i in done..k {
                let sibling = block::<N>(sig, i * (a as usize + 1) + 1 + h);
                let parent = idx[i] >> 1;
                let a_node = adr.with_word3(parent);
                if idx[i] & 1 == 0 {
                    vals[i] = thash_pair::<N>(seed, &a_node, &vals[i], &sibling);
                } else {
                    vals[i] = thash_pair::<N>(seed, &a_node, &sibling, &vals[i]);
                }
                idx[i] = parent;
            }
        }
        // Stack-allocated T_k (max k=35, N=32 -> 22 + 35*32 = 1142 bytes <= 1280 bytes).
        let mut buf = [0u8; 1280];
        let size = 22 + k * N;
        buf[..22].copy_from_slice(&pk_adrs.compress());
        for i in 0..k {
            buf[22 + N * i..22 + N * (i + 1)].copy_from_slice(&vals[i]);
        }
        buf[size] = 0x80;
        let total = (size + 17).div_ceil(128) * 128;
        buf[total - 2..total].copy_from_slice(&(((128 + size) * 8) as u16).to_be_bytes());
        if let Some(out) = crate::sha512::paired::compress_multi_1::<N>(&seed.state512, &buf[..total]) {
            return out;
        }
        let mut st = seed.state512;
        let mut off = 0;
        while off < total {
            st = crate::sha512::compress(&st, &buf, off);
            off += 128;
        }
        crate::hash::trunc512::<N>(&st)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::address::FORS_TREE;
    use crate::backend::portable;
    use crate::hash::seed_ctx;
    use proptest::prelude::*;

    /// The Arm subtree reduction equals the portable `fors_node` at every height it serves.
    fn check<const N: usize>() {
        if !arm_wide::available() {
            return;
        }
        let sk: [u8; N] = core::array::from_fn(|i| (i * 23 + 5) as u8);
        let seed = seed_ctx(&core::array::from_fn(|i| (i * 11 + 7) as u8));
        let adrs = Adrs::new().with_layer(0).with_tree(0xabcdef0123456789).with_type(FORS_TREE).with_keypair(42);
        for z in 0..=4 {
            assert_eq!(subtree(&sk, 5, z, &seed, adrs), portable(|| fors_node(&sk, 5, z, &seed, adrs)));
        }
    }

    #[test]
    fn arm_fors_subtrees_match_portable() {
        check::<16>();
        check::<24>();
        check::<32>();
    }

    /// Stamps one module per SHA-2 hash size (`N` = 16, 24, 32, used by the 128-, 192-
    /// and 256-bit SHA-2 sets) for each listed generic check. A check returns early on a
    /// CPU without the SHA-256 instructions, where the Arm path is not taken.
    macro_rules! test_hash_sizes {
        ($($check:ident),+ $(,)?) => {$(
            mod $check {
                #[test]
                fn n16() {
                    super::$check::<16>()
                }
                #[test]
                fn n24() {
                    super::$check::<24>()
                }
                #[test]
                fn n32() {
                    super::$check::<32>()
                }
            }
        )+};
    }

    test_hash_sizes!(node_matches_portable_for_every_type);

    /// Caller tree heights and indices (word2, word3): each byte boundary of
    /// both 16-bit halves.
    const WORDS: [u32; 12] = [
        0, 1, 0x0000_ffff, 0x0001_0000, 0x0001_0001, 0x00ff_0000, 0x0100_0000, 0x7fff_0000, 0x8000_0000,
        0x8000_0003, 0xffff_0000, 0xffff_ffff,
    ];

    /// Algorithm 15 hashes leaves and nodes under the caller's address type,
    /// for every value of the type byte, every height of a small subtree and
    /// whatever the caller's word2 and word3.
    fn node_matches_portable_for_every_type<const N: usize>() {
        if !arm_wide::available() {
            return;
        }
        let sk: [u8; N] = core::array::from_fn(|i| (i * 29 + 1) as u8);
        let seed = seed_ctx(&core::array::from_fn(|i| (i * 13 + 3) as u8));
        let base = Adrs::new().with_layer(5).with_tree(0x0102_0304_0506_0708);
        let addresses = (0..=0xff)
            .map(|typ| base.with_type(typ).with_keypair(42))
            .chain([FORS_TREE, 0, 1, 7, 0xff].into_iter().flat_map(|typ| {
                WORDS.map(|w| base.with_type(typ).with_keypair(42).with_word2(w).with_word3(w))
            }));
        for adrs in addresses {
            for z in 0..=3 {
                for i in [0, 3] {
                    assert_eq!(
                        fors_node(&sk, i, z, &seed, adrs),
                        portable(|| fors_node(&sk, i, z, &seed, adrs)),
                        "{:?}, z = {z}, i = {i}", adrs.compress()
                    );
                }
            }
        }
    }

    /// The address fields in order: layer, tree, type, key pair, word2, word3.
    type AdrsFields = (u32, u64, u32, u32, u32, u32);

    fn to_adrs((layer, tree, typ, keypair, word2, word3): AdrsFields) -> Adrs {
        Adrs::new()
            .with_layer(layer)
            .with_tree(tree)
            .with_type(typ)
            .with_keypair(keypair)
            .with_word2(word2)
            .with_word3(word3)
    }

    /// For one hash size: the Arm FORS node equals the portable code at any address,
    /// seed, node index and subtree height.
    macro_rules! proptest_hash_size {
        ($($module:ident => $n:literal),+ $(,)?) => {$(
            mod $module {
                use super::*;

                proptest! {
                    #![proptest_config(ProptestConfig::with_cases(64))]
                    #[test]
                    fn fors_node_matches_portable(
                        fields in any::<AdrsFields>(),
                        pk_seed in any::<[u8; $n]>(),
                        sk in any::<[u8; $n]>(),
                        z in 0u32..=4,
                        i in 0u32..1024,
                    ) {
                        if !arm_wide::available() {
                            return Ok(());
                        }
                        let adrs = to_adrs(fields);
                        let seed = seed_ctx(&pk_seed);
                        prop_assert_eq!(
                            fors_node::<$n>(&sk, i, z, &seed, adrs),
                            portable(|| fors_node::<$n>(&sk, i, z, &seed, adrs))
                        );
                    }
                }
            }
        )+};
    }

    proptest_hash_size!(arb16 => 16, arb24 => 24, arb32 => 32);
}
