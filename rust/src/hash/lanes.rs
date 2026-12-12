//! Equal-length runs arise in WOTS+ key generation and in FORS batches.
//! Step numbers need not be equal: each lane uses its own public address.
use super::trunc;
use crate::sha256::lanes::compress;

type Group = [[u8; 64]; 8];

/// Number of steps if all blocks take the same positive number of steps.
/// Zero defers to the sparse WOTS+ path or the scalar fallback.
fn common_steps(count: usize, start: &[u32], end: &[u32]) -> u32 {
    if count < 8 {
        return 0;
    }
    let mut i = 0;
    let lo = *start.get(i).expect("at least 8 starts");
    let hi = *end.get(i).expect("at least 8 ends");
    if hi <= lo {
        return 0;
    }
    let steps = hi - lo;
    i += 1;
    while i < count {
        let lo = *start.get(i).expect("i < count <= start.len()");
        let hi = *end.get(i).expect("i < count <= end.len()");
        if hi <= lo || hi - lo != steps {
            break;
        }
        i += 1;
    }
    if i == count {
        steps
    } else {
        0
    }
}

fn counters(group: &mut Group, start: &[u32; 8], step: u32) {
    let mut lane = 0;
    while lane < 8 {
        let t = *start.get(lane).expect("lane < 8") + step;
        let block = group.get_mut(lane).expect("lane < 8");
        block
            .get_mut(18..22)
            .expect("counter fits in block")
            .copy_from_slice(&t.to_be_bytes());
        lane += 1;
    }
}

fn store<const N: usize>(group: &mut Group, digests: &[[u32; 8]; 8]) {
    let mut lane = 0;
    while lane < 8 {
        let digest = digests.get(lane).expect("lane < 8");
        group
            .get_mut(lane)
            .expect("lane < 8")
            .get_mut(22..22 + N)
            .expect("22 + N <= 64")
            .copy_from_slice(&trunc::<N>(digest));
        lane += 1;
    }
}

fn run<const N: usize>(state: &[u32; 8], group: &mut Group, start: &[u32; 8], steps: u32) {
    let mut step = 0;
    while step < steps {
        counters(group, start, step);
        let digests = compress(state, group);
        store::<N>(group, &digests);
        step += 1;
    }
}

/// Return the first unprocessed block. Leave uniform-span tails to the scalar loop.
pub(super) fn process_groups<const N: usize>(
    state: &[u32; 8],
    blocks: &mut [[u8; 64]],
    start: &[u32],
    end: &[u32],
) -> usize {
    let steps = common_steps(blocks.len(), start, end);
    if steps == 0 {
        return sparse::process::<N>(state, blocks, start, end);
    }
    let mut i = 0;
    while blocks.len() - i >= 8 {
        let mut from = [0; 8];
        from.copy_from_slice(start.get(i..i + 8).expect("complete group of counters"));
        let mut group = [[0; 64]; 8];
        group.copy_from_slice(blocks.get(i..i + 8).expect("complete group of blocks"));
        run::<N>(state, &mut group, &from, steps);
        blocks
            .get_mut(i..i + 8)
            .expect("complete group of blocks")
            .copy_from_slice(&group);
        i += 8;
    }
    i
}

mod sparse;
