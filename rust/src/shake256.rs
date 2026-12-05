//! SHAKE256, the byte-oriented sponge of FIPS 202 §§5–6 with a 1088-bit rate.
//! Lanes use the index x + 5*y. Within a lane, byte zero is least significant.

#[cfg(all(
    feature = "platform-sha2",
    any(
        all(target_arch = "aarch64", target_endian = "little"),
        all(target_arch = "x86_64", target_feature = "sse2")
    )
))]
#[allow(unsafe_code)]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
#[allow(clippy::needless_range_loop, clippy::explicit_counter_loop, clippy::chunks_exact_to_as_chunks, clippy::manual_is_multiple_of, clippy::manual_div_ceil, clippy::unnecessary_sort_by, reason = "kept in the form the pinned translations were extracted from (scripts/check-platform-proof.sh): Aeneas does not translate the iterator adapters or `as_chunks` loops clippy suggests (aeneas-issues/)")]
pub(crate) mod parallel;

#[cfg(all(
    feature = "platform-sha2",
    target_arch = "x86_64",
    target_feature = "sse2"
))]
#[allow(unsafe_code)]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
#[allow(clippy::needless_range_loop, clippy::explicit_counter_loop, clippy::chunks_exact_to_as_chunks, clippy::manual_is_multiple_of, clippy::manual_div_ceil, clippy::unnecessary_sort_by, reason = "kept in the form the pinned translations were extracted from (scripts/check-platform-proof.sh): Aeneas does not translate the iterator adapters or `as_chunks` loops clippy suggests (aeneas-issues/)")]
mod stream_x86;

#[cfg(all(
    feature = "platform-sha2",
    target_arch = "aarch64",
    target_endian = "little",
    not(target_vendor = "apple")
))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
#[allow(clippy::needless_range_loop, clippy::explicit_counter_loop, clippy::chunks_exact_to_as_chunks, clippy::manual_is_multiple_of, clippy::manual_div_ceil, clippy::unnecessary_sort_by, reason = "kept in the form the pinned translations were extracted from (scripts/check-platform-proof.sh): Aeneas does not translate the iterator adapters or `as_chunks` loops clippy suggests (aeneas-issues/)")]
mod oriented;

use crate::util::{byte_at, set_byte, u64_at};

const RATE: usize = 136;
const RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

// FIPS 202 rho and pi. Fixed offsets let the compiler emit immediate rotations.
// Linux AArch64 with `platform-sha2` permutes in `oriented` instead.
#[cfg(any(test, not(all(feature = "platform-sha2", target_arch = "aarch64", target_endian = "little", not(target_vendor = "apple")))))]
#[inline]
fn rho_pi(a: &[u64; 25], d: &[u64; 5]) -> [u64; 25] {
    [
        (a[0] ^ d[0]).rotate_left(0),
        (a[6] ^ d[1]).rotate_left(44),
        (a[12] ^ d[2]).rotate_left(43),
        (a[18] ^ d[3]).rotate_left(21),
        (a[24] ^ d[4]).rotate_left(14),
        (a[3] ^ d[3]).rotate_left(28),
        (a[9] ^ d[4]).rotate_left(20),
        (a[10] ^ d[0]).rotate_left(3),
        (a[16] ^ d[1]).rotate_left(45),
        (a[22] ^ d[2]).rotate_left(61),
        (a[1] ^ d[1]).rotate_left(1),
        (a[7] ^ d[2]).rotate_left(6),
        (a[13] ^ d[3]).rotate_left(25),
        (a[19] ^ d[4]).rotate_left(8),
        (a[20] ^ d[0]).rotate_left(18),
        (a[4] ^ d[4]).rotate_left(27),
        (a[5] ^ d[0]).rotate_left(36),
        (a[11] ^ d[1]).rotate_left(10),
        (a[17] ^ d[2]).rotate_left(15),
        (a[23] ^ d[3]).rotate_left(56),
        (a[2] ^ d[2]).rotate_left(62),
        (a[8] ^ d[3]).rotate_left(55),
        (a[14] ^ d[4]).rotate_left(39),
        (a[15] ^ d[0]).rotate_left(41),
        (a[21] ^ d[1]).rotate_left(2),
    ]
}

#[cfg(any(test, not(all(feature = "platform-sha2", target_arch = "aarch64", target_endian = "little", not(target_vendor = "apple")))))]
#[inline]
fn chi(b: &[u64; 25]) -> [u64; 25] {
    [
        b[0] ^ (!b[1] & b[2]),
        b[1] ^ (!b[2] & b[3]),
        b[2] ^ (!b[3] & b[4]),
        b[3] ^ (!b[4] & b[0]),
        b[4] ^ (!b[0] & b[1]),
        b[5] ^ (!b[6] & b[7]),
        b[6] ^ (!b[7] & b[8]),
        b[7] ^ (!b[8] & b[9]),
        b[8] ^ (!b[9] & b[5]),
        b[9] ^ (!b[5] & b[6]),
        b[10] ^ (!b[11] & b[12]),
        b[11] ^ (!b[12] & b[13]),
        b[12] ^ (!b[13] & b[14]),
        b[13] ^ (!b[14] & b[10]),
        b[14] ^ (!b[10] & b[11]),
        b[15] ^ (!b[16] & b[17]),
        b[16] ^ (!b[17] & b[18]),
        b[17] ^ (!b[18] & b[19]),
        b[18] ^ (!b[19] & b[15]),
        b[19] ^ (!b[15] & b[16]),
        b[20] ^ (!b[21] & b[22]),
        b[21] ^ (!b[22] & b[23]),
        b[22] ^ (!b[23] & b[24]),
        b[23] ^ (!b[24] & b[20]),
        b[24] ^ (!b[20] & b[21]),
    ]
}

#[cfg(any(test, not(all(feature = "platform-sha2", target_arch = "aarch64", target_endian = "little", not(target_vendor = "apple")))))]
fn round(a: &[u64; 25], rc: u64) -> [u64; 25] {
    let mut parity = [0u64; 5];
    let mut x: usize = 0;
    while x < 5 {
        let v = u64_at(a, x)
            ^ u64_at(a, x.saturating_add(5))
            ^ u64_at(a, x.saturating_add(10))
            ^ u64_at(a, x.saturating_add(15))
            ^ u64_at(a, x.saturating_add(20));
        if let Some(slot) = parity.get_mut(x) {
            *slot = v;
        }
        x = x.saturating_add(1);
    }
    let mut d = [0u64; 5];
    let mut x: usize = 0;
    while x < 5 {
        let v = u64_at(&parity, x.saturating_add(4) % 5) ^ u64_at(&parity, x.saturating_add(1) % 5).rotate_left(1);
        if let Some(slot) = d.get_mut(x) {
            *slot = v;
        }
        x = x.saturating_add(1);
    }

    let b = rho_pi(a, &d);
    let mut out = chi(&b);
    out[0] ^= rc;
    out
}

fn permute(state: &mut [u64; 25]) {
    #[cfg(all(feature = "parallel", target_arch = "x86_64", target_feature = "sse2"))]
    if crate::sha256::x86::avx512_available() {
        // Absorbing an all-zero rate block applies exactly one Keccak permutation.
        stream_x86::blocks(state, &[0; RATE]);
        return;
    }
    #[cfg(all(
        feature = "platform-sha2",
        target_arch = "aarch64",
        target_endian = "little",
        target_vendor = "apple"
    ))]
    if crate::sha512::hw::arm::available() {
        parallel::single(state);
        return;
    }
    #[cfg(all(
        feature = "platform-sha2",
        target_arch = "aarch64",
        target_endian = "little",
        not(target_vendor = "apple")
    ))]
    {
        oriented::permute(state);
    }
    #[cfg(not(all(
        feature = "platform-sha2",
        target_arch = "aarch64",
        target_endian = "little",
        not(target_vendor = "apple")
    )))]
    {
        let mut i: usize = 0;
        while i < 24 {
            *state = round(state, u64_at(&RC, i));
            i = i.saturating_add(1);
        }
    }
}

/// Incrementally absorbs separate fields without allocating their concatenation.
pub(crate) struct Sponge {
    lanes: [u64; 25],
    pos: usize,
}

impl Sponge {
    pub(crate) fn new() -> Self {
        Self {
            lanes: [0; 25],
            pos: 0,
        }
    }

    pub(crate) fn absorb(&mut self, data: &[u8]) {
        let mut i = 0;
        #[cfg(feature = "platform-sha2")]
        #[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
        {
            // Reach a lane boundary before reading successive little-endian words.
            while !self.pos.is_multiple_of(8) && i < data.len() {
                self.lanes[self.pos / 8] ^= (data[i] as u64) << (8 * (self.pos % 8));
                self.pos += 1;
                i += 1;
                if self.pos == RATE {
                    permute(&mut self.lanes);
                    self.pos = 0;
                }
            }
            #[cfg(any(
                all(target_arch = "x86_64", target_feature = "sse2"),
                all(target_arch = "aarch64", target_endian = "little")
            ))]
            if data.len() - i >= 2 * RATE {
                // Complete the partially absorbed block before passing consecutive
                // full blocks to the architecture-specific message kernel.
                while self.pos != 0 {
                    self.lanes[self.pos / 8] ^=
                        u64::from_le_bytes(data[i..i + 8].try_into().unwrap());
                    i += 8;
                    self.pos += 8;
                    if self.pos == RATE {
                        permute(&mut self.lanes);
                        self.pos = 0;
                    }
                }
                let used = (data.len() - i) / RATE * RATE;
                #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
                if crate::sha256::x86::avx512_available() {
                    stream_x86::blocks(&mut self.lanes, &data[i..i + used]);
                    i += used;
                }
                #[cfg(all(target_arch = "aarch64", target_vendor = "apple"))]
                if crate::sha512::hw::arm::available() {
                    parallel::blocks(&mut self.lanes, &data[i..i + used]);
                    i += used;
                }
                #[cfg(all(target_arch = "aarch64", not(target_vendor = "apple")))]
                {
                    oriented::blocks(&mut self.lanes, &data[i..i + used]);
                    i += used;
                }
            }
            while data.len() - i >= 8 {
                let word = u64::from_le_bytes(data[i..i + 8].try_into().unwrap());
                self.lanes[self.pos / 8] ^= word;
                self.pos += 8;
                i += 8;
                if self.pos == RATE {
                    permute(&mut self.lanes);
                    self.pos = 0;
                }
            }
        }
        while i < data.len() {
            let v = u64::from(byte_at(data, i)) << (self.pos % 8).saturating_mul(8);
            if let Some(lane) = self.lanes.get_mut(self.pos / 8) {
                *lane ^= v;
            }
            self.pos = self.pos.saturating_add(1);
            if self.pos == RATE {
                permute(&mut self.lanes);
                self.pos = 0;
            }
            i = i.saturating_add(1);
        }
    }

    pub(crate) fn finish(mut self, out: &mut [u8]) {
        let pad = 0x1fu64 << (self.pos % 8).saturating_mul(8);
        if let Some(lane) = self.lanes.get_mut(self.pos / 8) {
            *lane ^= pad;
        }
        self.lanes[RATE / 8 - 1] ^= 1u64 << 63;
        permute(&mut self.lanes);
        let mut pos: usize = 0;
        let mut i: usize = 0;
        while i < out.len() {
            if pos == RATE {
                permute(&mut self.lanes);
                pos = 0;
            }
            let b = (u64_at(&self.lanes, pos / 8) >> (pos % 8).saturating_mul(8)).to_le_bytes()[0];
            set_byte(out, i, b);
            pos = pos.saturating_add(1);
            i = i.saturating_add(1);
        }
    }
}

/// SHAKE256 with caller-selected output length, in bytes.
pub fn shake256(input: &[u8], output: &mut [u8]) {
    let mut sponge = Sponge::new();
    sponge.absorb(input);
    sponge.finish(output);
}

#[cfg(test)]
mod tests {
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
    use super::{Sponge, RATE};
    use sha3::digest::{ExtendableOutput, Update};

    #[test]
    fn streaming_absorption_matches_shake256_at_every_rate_offset() {
        let message: [u8; 6 * RATE] = core::array::from_fn(|i| (i * 37 + 11) as u8);
        for prefix in 0..RATE {
            for tail in [2 * RATE - 1, 2 * RATE, 2 * RATE + 1, 4 * RATE + 7] {
                let end = prefix + tail;
                let mut expected = [0u8; RATE + 1];
                sha3::Shake256::default()
                    .chain(&message[..end])
                    .finalize_xof_into(&mut expected);
                let mut sponge = Sponge::new();
                sponge.absorb(&message[..prefix]);
                sponge.absorb(&message[prefix..end]);
                let mut actual = [0u8; RATE + 1];
                sponge.finish(&mut actual);
                assert_eq!(actual, expected, "prefix {prefix}, tail {tail}");
            }
        }
    }
}
