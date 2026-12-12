//! Independent SHA-256 blocks with one initial state. Rows are words,
//! columns are lanes, so the compiler can vectorize without target intrinsics.
//! The scalar entry point uses one column. Chain batches use eight.
use super::{load_be32, round_values, schedule_word, K};

type Row<const L: usize> = [u32; L];
type State<const L: usize> = [Row<L>; 8];
type Schedule<const L: usize> = [Row<L>; 64];

#[inline]
fn read<const L: usize>(v: &State<L>, lane: usize) -> [u32; 8] {
    let mut out = [0; 8];
    let mut i = 0;
    while i < 8 {
        *out.get_mut(i).expect("i < 8") = *v.get(i).expect("i < 8").get(lane).expect("lane < L");
        i += 1;
    }
    out
}

#[inline]
fn step<const L: usize>(v: &mut State<L>, lane: usize, k: u32, word: u32) {
    let next = round_values(read(v, lane), k, word);
    let mut i = 0;
    while i < 8 {
        *v.get_mut(i)
            .expect("i < 8")
            .get_mut(lane)
            .expect("lane < L") = *next.get(i).expect("i < 8");
        i += 1;
    }
}

#[inline]
fn input_round<const L: usize>(
    v: &mut State<L>,
    w: &mut Schedule<L>,
    blocks: &[[u8; 64]; L],
    i: usize,
) {
    let k = *K.get(i).expect("i < 16");
    let mut lane = 0;
    while lane < L {
        let word = load_be32(blocks.get(lane).expect("lane < L"), i * 4);
        *w.get_mut(i)
            .expect("i < 16")
            .get_mut(lane)
            .expect("lane < L") = word;
        step(v, lane, k, word);
        lane += 1;
    }
}

// Without inlining here LLVM may fully unroll the batch loop before it
// sees the column operations, expanding the x86-64 kernel to about 48 KiB.
#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "expose the column loop to the vectorizer before unrolling"
)]
fn schedule_round<const L: usize>(v: &mut State<L>, w: &mut Schedule<L>, i: usize) {
    let k = *K.get(i).expect("i < 64");
    let sigma0_input = *w.get(i - 15).expect("16 <= i < 64");
    let sigma1_input = *w.get(i - 2).expect("16 <= i < 64");
    let first = *w.get(i - 16).expect("16 <= i < 64");
    let middle = *w.get(i - 7).expect("16 <= i < 64");
    let mut lane = 0;
    while lane < L {
        let word = schedule_word(
            *sigma0_input.get(lane).expect("lane < L"),
            *sigma1_input.get(lane).expect("lane < L"),
            *first.get(lane).expect("lane < L"),
            *middle.get(lane).expect("lane < L"),
        );
        *w.get_mut(i)
            .expect("16 <= i < 64")
            .get_mut(lane)
            .expect("lane < L") = word;
        step(v, lane, k, word);
        lane += 1;
    }
}

/// Feed independent blocks through the same 64 rounds and message schedule.
pub(crate) fn compress<const L: usize>(state: &[u32; 8], blocks: &[[u8; 64]; L]) -> [[u32; 8]; L] {
    let mut w = [[0u32; L]; 64];
    let mut v = [
        [state[0]; L],
        [state[1]; L],
        [state[2]; L],
        [state[3]; L],
        [state[4]; L],
        [state[5]; L],
        [state[6]; L],
        [state[7]; L],
    ];
    let mut i = 0;
    while i < 16 {
        input_round(&mut v, &mut w, blocks, i);
        i += 1;
    }
    while i < 64 {
        schedule_round(&mut v, &mut w, i);
        schedule_round(&mut v, &mut w, i + 1);
        schedule_round(&mut v, &mut w, i + 2);
        schedule_round(&mut v, &mut w, i + 3);
        i += 4;
    }
    // Transpose back to the caller's block order and add the initial state.
    let mut out = [[0u32; 8]; L];
    let mut lane = 0;
    while lane < L {
        let work = read(&v, lane);
        *out.get_mut(lane).expect("lane < L") = [
            state[0].wrapping_add(work[0]),
            state[1].wrapping_add(work[1]),
            state[2].wrapping_add(work[2]),
            state[3].wrapping_add(work[3]),
            state[4].wrapping_add(work[4]),
            state[5].wrapping_add(work[5]),
            state[6].wrapping_add(work[6]),
            state[7].wrapping_add(work[7]),
        ];
        lane += 1;
    }
    out
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    proptest! {
        #[test]
        fn columns_are_independent(state in any::<[u32; 8]>(), blocks in any::<[[u8; 64]; 8]>()) {
            let out = super::compress(&state, &blocks);
            for (block, got) in blocks.iter().zip(out) {
                let mut expected = state;
                sha2::compress256(&mut expected, &[(*block).into()]);
                prop_assert_eq!(got, expected);
                prop_assert_eq!(got, crate::sha256::compress_portable(&state, block, 0));
            }
        }
    }
}
