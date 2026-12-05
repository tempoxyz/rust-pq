//! `sha256_from` / `sha512_from` continue a hash after a prefix of `pre`
//! bytes. The padding's length field is the whole message length
//! `pre + msg.len()` in bits: modulo 2^64 for SHA-256 and as a 128-bit
//! integer for SHA-512, for every `pre` up to `usize::MAX`. The reference
//! pads by hand and compresses with the `sha2` crate.

use proptest::prelude::*;
use sha2::digest::generic_array::GenericArray;
use sha2::{Digest, Sha256, Sha512};
use slhdsa::{sha256, sha512};

fn reference256(state: &[u32; 8], pre: usize, msg: &[u8]) -> [u8; 32] {
    let bits = ((pre as u128 + msg.len() as u128) * 8) as u64;
    let mut p = msg.to_vec();
    p.push(0x80);
    while p.len() % 64 != 56 {
        p.push(0);
    }
    p.extend_from_slice(&bits.to_be_bytes());
    let blocks: Vec<_> = p.chunks(64).map(GenericArray::clone_from_slice).collect();
    let mut st = *state;
    sha2::compress256(&mut st, &blocks);
    let mut out = [0u8; 32];
    for (o, w) in out.chunks_mut(4).zip(st) {
        o.copy_from_slice(&w.to_be_bytes());
    }
    out
}

fn reference512(state: &[u64; 8], pre: usize, msg: &[u8]) -> [u8; 64] {
    let bits = (pre as u128 + msg.len() as u128) * 8;
    let mut p = msg.to_vec();
    p.push(0x80);
    while p.len() % 128 != 112 {
        p.push(0);
    }
    p.extend_from_slice(&bits.to_be_bytes());
    let blocks: Vec<_> = p.chunks(128).map(GenericArray::clone_from_slice).collect();
    let mut st = *state;
    sha2::compress512(&mut st, &blocks);
    let mut out = [0u8; 64];
    for (o, w) in out.chunks_mut(8).zip(st) {
        o.copy_from_slice(&w.to_be_bytes());
    }
    out
}

/// Prefix lengths (multiples of `block`) at and around the limits: small
/// values, 2^32, past 2^61 bytes (where the bit count exceeds 64 bits), and
/// the largest multiples of `block` below `usize::MAX`.
fn prefix_lengths(block: usize) -> Vec<usize> {
    let top = usize::MAX & !(block - 1);
    vec![
        0,
        block,
        1 << 20,
        (u32::MAX as usize) & !(block - 1),
        (u32::MAX as usize).wrapping_add(1),
        usize::MAX / 4 + 1,
        (usize::MAX >> 1) & !(block - 1),
        top - 2 * block,
        top - block,
        top,
    ]
}

macro_rules! test_sha2_from {
    ($name:ident, $from:path, $h0:path, $reference:ident, $digest:ty, $block:expr) => {
        mod $name {
            use super::*;

            fn message() -> Vec<u8> {
                (0..3 * $block + 2).map(|i| (i * 13 + 5) as u8).collect()
            }

            #[test]
            fn matches_digest_without_prefix() {
                let msg = message();
                for len in 0..=msg.len() {
                    let m = &msg[..len];
                    assert_eq!($from(&$h0, 0, m)[..], <$digest>::digest(m)[..], "len {len}");
                }
            }

            #[test]
            fn length_field_counts_the_prefix() {
                let msg = message();
                for pre in prefix_lengths($block) {
                    for len in 0..=msg.len() {
                        let m = &msg[..len];
                        assert_eq!($from(&$h0, pre, m), $reference(&$h0, pre, m), "pre {pre:#x} len {len}");
                    }
                }
            }
        }
    };
}

test_sha2_from!(sha256_from_tests, sha256::sha256_from, sha256::H0, reference256, Sha256, 64usize);
test_sha2_from!(sha512_from_tests, sha512::sha512_from, sha512::H0, reference512, Sha512, 128usize);

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn sha256_from_arbitrary_state_prefix_and_msg(
        state in prop::array::uniform8(any::<u32>()),
        raw_pre in any::<usize>(),
        msg in prop::collection::vec(any::<u8>(), 0..=512),
    ) {
        let pre = raw_pre & !63usize;
        prop_assert_eq!(sha256::sha256_from(&state, pre, &msg), reference256(&state, pre, &msg));
    }

    #[test]
    fn sha512_from_arbitrary_state_prefix_and_msg(
        state in prop::array::uniform8(any::<u64>()),
        raw_pre in any::<usize>(),
        msg in prop::collection::vec(any::<u8>(), 0..=512),
    ) {
        let pre = raw_pre & !127usize;
        prop_assert_eq!(sha512::sha512_from(&state, pre, &msg), reference512(&state, pre, &msg));
    }
}
