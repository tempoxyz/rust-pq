//! `sha256_from` / `sha512_from` continue a hash after a prefix of `pre`
//! bytes. The padding's length field is the whole message length
//! `pre + msg.len()` in bits, as a 64-bit integer for SHA-256 and a 128-bit one
//! for SHA-512. A length that does not fit (FIPS 180-4 limits SHA-256 messages
//! to under 2^64 bits), or a `pre + msg.len()` past `usize::MAX`, panics rather
//! than wrapping. The reference pads by hand and compresses with the `sha2` crate.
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
use sha2::digest::generic_array::GenericArray;
use slhdsa::{sha256, sha512};

fn reference256(state: &[u32; 8], pre: usize, msg: &[u8]) -> [u8; 32] {
    let bits = u64::try_from((pre as u128 + msg.len() as u128) * 8).expect("the test keeps under 2^64 bits");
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

/// A message of three blocks and two bytes, so every tail length is covered.
fn message(block: usize) -> Vec<u8> {
    (0..3 * block + 2).map(|i| (i * 13 + 5) as u8).collect()
}

/// The largest prefix (a multiple of `block`) for which every length of `message` fits.
fn top_prefix(block: usize, max_total: u128) -> usize {
    let top = max_total.min(usize::MAX as u128) - message(block).len() as u128;
    usize::try_from(top).expect("below usize::MAX") & !(block - 1)
}

/// Prefix lengths (multiples of `block`) from 0 up to the largest that fits, so none
/// overflows `usize` with a message appended on 32-bit targets.
fn prefix_lengths(block: usize, max_total: u128) -> Vec<usize> {
    let top = top_prefix(block, max_total);
    let mut v: Vec<usize> = [0, block, 1 << 20, (u32::MAX as usize) & !(block - 1)]
        .into_iter()
        .filter(|&pre| pre <= top)
        .collect();
    v.extend([(top / 2) & !(block - 1), top - block, top]);
    v
}

/// SHA-256's length field holds under 2^64 bits: at most 2^61 - 1 bytes.
const SHA256_MAX_BYTES: u128 = (1 << 61) - 1;

#[test]
fn sha256_from_matches_digest_without_prefix() {
    use sha2::Digest;
    let msg = message(64);
    for len in 0..=msg.len() {
        assert_eq!(sha256::sha256_from(&sha256::H0, 0, &msg[..len])[..], sha2::Sha256::digest(&msg[..len])[..]);
    }
}

#[test]
fn sha512_from_matches_digest_without_prefix() {
    use sha2::Digest;
    let msg = message(128);
    for len in 0..=msg.len() {
        assert_eq!(sha512::sha512_from(&sha512::H0, 0, &msg[..len])[..], sha2::Sha512::digest(&msg[..len])[..]);
    }
}

#[test]
fn sha256_length_field_counts_the_prefix() {
    let msg = message(64);
    for pre in prefix_lengths(64, SHA256_MAX_BYTES) {
        for len in 0..=msg.len() {
            let m = &msg[..len];
            assert_eq!(sha256::sha256_from(&sha256::H0, pre, m), reference256(&sha256::H0, pre, m), "pre {pre:#x} len {len}");
        }
    }
}

#[test]
fn sha512_length_field_counts_the_prefix() {
    let msg = message(128);
    for pre in prefix_lengths(128, u128::MAX) {
        for len in 0..=msg.len() {
            let m = &msg[..len];
            assert_eq!(sha512::sha512_from(&sha512::H0, pre, m), reference512(&sha512::H0, pre, m), "pre {pre:#x} len {len}");
        }
    }
}

/// 2^61 bytes is 2^64 bits, one past what SHA-256's length field holds.
#[test]
#[cfg(target_pointer_width = "64")]
#[should_panic(expected = "SHA-256 bit length fits in u64")]
fn sha256_refuses_a_message_of_2_pow_64_bits() {
    let _ = sha256::sha256_from(&sha256::H0, 1 << 61, &[]);
}

#[test]
#[should_panic(expected = "SHA-256 message length fits in usize")]
fn sha256_refuses_a_length_past_usize_max() {
    let _ = sha256::sha256_from(&sha256::H0, usize::MAX & !63, &[0; 64]);
}

#[test]
#[should_panic(expected = "SHA-512 message length fits in usize")]
fn sha512_refuses_a_length_past_usize_max() {
    let _ = sha512::sha512_from(&sha512::H0, usize::MAX & !127, &[0; 128]);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn sha256_from_arbitrary_state_prefix_and_msg(
        state in any::<[u32; 8]>(),
        raw_pre in any::<usize>(),
        msg in prop::collection::vec(any::<u8>(), 0..=512),
    ) {
        let pre = (raw_pre % top_prefix(64, SHA256_MAX_BYTES - 512)) & !63;
        prop_assert_eq!(sha256::sha256_from(&state, pre, &msg), reference256(&state, pre, &msg));
    }

    #[test]
    fn sha512_from_arbitrary_state_prefix_and_msg(
        state in any::<[u64; 8]>(),
        raw_pre in any::<usize>(),
        msg in prop::collection::vec(any::<u8>(), 0..=512),
    ) {
        let pre = (raw_pre % (usize::MAX - 1024)) & !127;
        prop_assert_eq!(sha512::sha512_from(&state, pre, &msg), reference512(&state, pre, &msg));
    }
}
