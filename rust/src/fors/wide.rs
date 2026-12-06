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
    crate::sha256::x86::fors_leaves(&seed.state, sk_seed, adrs, index << height, &mut nodes[..n]);
    for level in 1..=height {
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

/// The few nodes left of one authentication-path subtree once its rows are
/// too short for a lane group: `count` nodes at `level`, of the subtree at
/// (`height`, `index`), whose root goes to block `slot` of the signature.
struct Stump<const N: usize> {
    nodes: [[u8; N]; 8],
    count: usize,
    level: u32,
    height: u32,
    index: u32,
    slot: usize,
}

/// Halves a row in place while a lane group of parents remains.
fn shrink<const N: usize>(
    seed: &Seed<N>,
    adrs: Adrs,
    index: u32,
    height: u32,
    nodes: &mut [[u8; N]],
    mut count: usize,
    mut level: u32,
) -> (usize, u32) {
    while count >= 16 {
        level += 1;
        count /= 2;
        let address = adrs.with_word2(level);
        let first = index << (height - level);
        let done = crate::sha512::parents::parents(&seed.state512, address, first, nodes, count);
        for j in done..count {
            nodes[j] = thash_pair(seed, &address.with_word3(first + j as u32), &nodes[2 * j], &nodes[2 * j + 1]);
        }
    }
    (count, level)
}

/// The subtree at (`height`, `index`), reduced to at most 8 nodes of one level.
fn reduce<const N: usize>(
    sk_seed: &[u8; N],
    index: u32,
    height: u32,
    seed: &Seed<N>,
    adrs: Adrs,
) -> ([[u8; N]; 8], usize, u32) {
    let mut top = [[0u8; N]; 8];
    if height <= BATCH_HEIGHT {
        let n = 1usize << height;
        let mut nodes = [[0u8; N]; BATCH];
        crate::sha256::x86::fors_leaves(&seed.state, sk_seed, adrs, index << height, &mut nodes[..n]);
        let (count, level) = shrink(seed, adrs, index, height, &mut nodes, n, 0);
        top[..count].copy_from_slice(&nodes[..count]);
        (top, count, level)
    } else {
        // Each 128-leaf part leaves 8 nodes at level 4; together they are one row.
        let parts = 1usize << (height - BATCH_HEIGHT);
        let mut row = alloc::vec![[0u8; N]; parts * 8];
        for part in 0..parts {
            let (nodes, _, _) = reduce(sk_seed, (index << (height - BATCH_HEIGHT)) + part as u32, BATCH_HEIGHT, seed, adrs);
            row[part * 8..part * 8 + 8].copy_from_slice(&nodes);
        }
        let (count, level) = shrink(seed, adrs, index, height, &mut row, parts * 8, BATCH_HEIGHT - 3);
        top[..count].copy_from_slice(&row[..count]);
        (top, count, level)
    }
}

/// Algorithm 16 for `n > 16`. A subtree's top three levels have fewer than 8
/// nodes, too few for the SHA-512 lanes on their own, so those levels are
/// hashed for all `k·a` authentication-path subtrees together.
pub(crate) fn sign<const N: usize>(p: &Params, md: &[u8], sk_seed: &[u8; N], seed: &Seed<N>, adrs: Adrs) -> Vec<u8> {
    let a = p.a;
    let k = p.k as usize;
    let stride = a as usize + 1;
    let indices = base_2b(md, a, k);
    let mut sig = alloc::vec![0u8; k * stride * N];
    let mut stumps: Vec<Stump<N>> = Vec::with_capacity(k * a as usize);
    for t in 0..k {
        let idx = indices[t];
        let sk = fors_sk_gen::<N>(sk_seed, seed, adrs, ((t as u32) << a) + idx);
        sig[t * stride * N..][..N].copy_from_slice(&sk);
        for height in 0..a {
            let index = ((t as u32) << (a - height)) + ((idx >> height) ^ 1);
            let (nodes, count, level) = reduce(sk_seed, index, height, seed, adrs);
            stumps.push(Stump { nodes, count, level, height, index, slot: t * stride + 1 + height as usize });
        }
    }
    let mut addresses: Vec<Adrs> = Vec::with_capacity(4 * stumps.len());
    let mut children: Vec<[u8; N]> = Vec::with_capacity(8 * stumps.len());
    let mut parents: Vec<[u8; N]> = Vec::with_capacity(4 * stumps.len());
    for width in [8usize, 4, 2] {
        addresses.clear();
        children.clear();
        for stump in stumps.iter().filter(|s| s.count == width) {
            let address = adrs.with_word2(stump.level + 1);
            let first = stump.index << (stump.height - stump.level - 1);
            for j in 0..width / 2 {
                addresses.push(address.with_word3(first + j as u32));
            }
            children.extend_from_slice(&stump.nodes[..width]);
        }
        parents.clear();
        parents.resize(addresses.len(), [0u8; N]);
        let done = crate::sha512::parents::scattered(&seed.state512, &addresses, &children, &mut parents);
        for j in done..addresses.len() {
            parents[j] = thash_pair(seed, &addresses[j], &children[2 * j], &children[2 * j + 1]);
        }
        let mut next = 0;
        for stump in stumps.iter_mut().filter(|s| s.count == width) {
            stump.nodes[..width / 2].copy_from_slice(&parents[next..next + width / 2]);
            next += width / 2;
            stump.count = width / 2;
            stump.level += 1;
        }
    }
    for stump in &stumps {
        sig[stump.slot * N..][..N].copy_from_slice(&stump.nodes[0]);
    }
    sig
}
