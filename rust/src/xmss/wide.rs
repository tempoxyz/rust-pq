//! Batch consecutive WOTS keys across leaf boundaries to fill all 16 SHA-256 lanes.
use super::*;
pub(super) fn batch_root<const N: usize>(
    sk_seed: &[u8; N],
    index: u32,
    height: u32,
    seed: &Seed<N>,
    adrs: Adrs,
) -> [u8; N] {
    // The callers (inside the crate) only ask for nodes whose leaves are 32-bit
    // indices: the leaf indices below are computed in u32.
    debug_assert!(height < 32 && ((index as u64 + 1) << height) <= 1u64 << 32, "xmss node index out of range");
    let first = index << height;
    let count = 1usize << height;
    let mut roots = [[0u8; N]; 16];
    if N == 16 {
        keys::<N, 16, 640>(seed, sk_seed, adrs, first, &mut roots[..count]);
    } else if N == 24 {
        keys::<N, 8, 1280>(seed, sk_seed, adrs, first, &mut roots[..count]);
    } else {
        keys::<N, 8, 2304>(seed, sk_seed, adrs, first, &mut roots[..count]);
    }
    for level in 1..=height {
        let adr = adrs.with_type(TREE).with_word2(level);
        for j in 0..count >> level {
            roots[j] = hash2(
                seed,
                &adr.with_word3((first >> level) + j as u32),
                &roots[2 * j],
                &roots[2 * j + 1],
            );
        }
    }
    roots[0]
}

fn keys<const N: usize, const G: usize, const L: usize>(
    seed: &Seed<N>,
    sk_seed: &[u8; N],
    adrs: Adrs,
    first: u32,
    roots: &mut [[u8; N]],
) {
    let len = 2 * N + LEN2;
    for (group, keys) in roots.chunks_mut(G).enumerate() {
        let first = first + (group * G) as u32;
        let mut messages = [[0u8; L]; G];
        let size = 22 + len * N;
        let block = if N == 16 { 64 } else { 128 };
        // Only the rows this group uses: an unused row's key-pair index can pass
        // u32::MAX in the last subtree.
        for (i, m) in messages.iter_mut().enumerate().take(keys.len()) {
            prepare_message(m, adrs, first + i as u32, size, block);
        }
        crate::sha256::x86::wots_endpoints(
            &seed.state,
            sk_seed,
            adrs,
            first,
            &mut messages[..keys.len()],
        );
        if N == 16 {
            crate::sha256::x86::key_digests(&seed.state, &messages[..keys.len()], keys);
        } else {
            crate::sha512::x86::key_digests(&seed.state512, &messages[..keys.len()], keys);
        }
    }
}

#[inline(always)]
fn prepare_message<const L: usize>(
    m: &mut [u8; L],
    adrs: Adrs,
    keypair: u32,
    size: usize,
    block: usize,
) {
    use crate::address::WOTS_PK;
    m[..22].copy_from_slice(&adrs.with_type(WOTS_PK).with_keypair(keypair).compress());
    m[size] = 0x80;
    m[L - 2..].copy_from_slice(&(((block + size) * 8) as u16).to_be_bytes());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::seed_ctx;

    fn ref_node<const N: usize>(sk_seed: &[u8; N], i: u32, z: u32, seed: &Seed<N>, adrs: Adrs) -> [u8; N] {
        if z == 0 {
            wots_pk_gen::<N>(sk_seed, seed, adrs.with_type(WOTS_HASH).with_keypair(i))
        } else {
            let l = ref_node(sk_seed, 2 * i, z - 1, seed, adrs);
            let r = ref_node(sk_seed, 2 * i + 1, z - 1, seed, adrs);
            hash2::<N>(seed, &adrs.with_type(TREE).with_word2(z).with_word3(i), &l, &r)
        }
    }

    fn check_last_subtree<const N: usize>() {
        if !crate::sha256::x86::avx512_available() {
            return;
        }
        let sk: [u8; N] = core::array::from_fn(|i| (i * 19 + 3) as u8);
        let seed = seed_ctx(&core::array::from_fn(|i| (i * 7 + 11) as u8));
        let adrs = Adrs::new().with_layer(2).with_tree(0x77);
        for z in 2..=4u32 {
            // The last subtree whose leaves are 32-bit indices: its group has unused rows
            // past u32::MAX, which must not be computed (overflow checks are on in tests).
            let i = (1u32 << (32 - z)) - 1;
            assert_eq!(batch_root::<N>(&sk, i, z, &seed, adrs), ref_node(&sk, i, z, &seed, adrs), "N = {N}, z = {z}");
        }
    }

    #[test]
    fn wide_batch_root_last_subtree() {
        check_last_subtree::<16>();
        check_last_subtree::<24>();
        check_last_subtree::<32>();
    }
}
