//! WOTS+ verification has a different public start digit in each chain.
//! At each step, pack only chains whose half-open range contains that step.
//! Thus even highly uneven ranges leave at most seven idle lanes per step.
use super::{run, Group};
use crate::params::W;

/// Avoid scanning small tails or iterating over arbitrary 32-bit ranges.
fn bounded(count: usize, end: &[u32]) -> bool {
    if count < 32 {
        return false;
    }
    for limit in end.get(0..count).expect("one end per block") {
        if *limit >= W {
            return false;
        }
    }
    true
}

/// A chain is live exactly between its start digit and its exclusive end.
#[inline]
fn live(lo: u32, hi: u32, step: u32) -> bool {
    lo <= step && step < hi
}

/// Pack public chain indices once per batch. Share the scan across all digest sizes.
#[inline(never)]
fn select(
    mut cursor: usize,
    count: usize,
    start: &[u32],
    end: &[u32],
    step: u32,
) -> ([usize; 8], usize, usize) {
    let mut positions = [0; 8];
    let mut used = 0;
    while cursor < count && used < 8 {
        let lo = *start.get(cursor).expect("cursor < count <= start.len()");
        let hi = *end.get(cursor).expect("cursor < count <= end.len()");
        // Write before advancing so the compiler can use a mask:
        // an inactive position is overwritten by the next candidate.
        *positions.get_mut(used).expect("used < 8") = cursor;
        used += usize::from(live(lo, hi, step));
        cursor += 1;
    }
    (positions, used, cursor)
}

fn gather(blocks: &[[u8; 64]], positions: &[usize; 8], used: usize) -> Group {
    let mut group = [[0; 64]; 8];
    for lane in 0..used {
        let i = *positions.get(lane).expect("lane < used <= 8");
        *group.get_mut(lane).expect("lane < used <= 8") = *blocks.get(i).expect("selected block");
    }
    group
}

fn scatter(blocks: &mut [[u8; 64]], positions: &[usize; 8], used: usize, group: &Group) {
    for lane in 0..used {
        let i = *positions.get(lane).expect("lane < used <= 8");
        *blocks.get_mut(i).expect("selected block") = *group.get(lane).expect("lane < used <= 8");
    }
}

fn wave<const N: usize>(
    state: &[u32; 8],
    blocks: &mut [[u8; 64]],
    start: &[u32],
    end: &[u32],
    step: u32,
) {
    let mut cursor = 0;
    while cursor < blocks.len() {
        let (positions, used, next) = select(cursor, blocks.len(), start, end, step);
        if used != 0 {
            let mut group = gather(blocks, &positions, used);
            run::<N>(state, &mut group, &[step; 8], 1);
            scatter(blocks, &positions, used, &group);
        }
        cursor = next;
    }
}

/// Return the length of the processed prefix, or zero for the scalar fallback.
pub(super) fn process<const N: usize>(
    state: &[u32; 8],
    blocks: &mut [[u8; 64]],
    start: &[u32],
    end: &[u32],
) -> usize {
    if !bounded(blocks.len(), end) {
        return 0;
    }
    for step in 0..W - 1 {
        wave::<N>(state, blocks, start, end, step);
    }
    blocks.len()
}
