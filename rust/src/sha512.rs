//! SHA-512 (FIPS 180-4) and HMAC-SHA-512 (FIPS 198-1).
//!
//! Written to mirror the standard as directly as possible. Used by the
//! parameter sets with n = 24 and n = 32 for `H`, `T_l`, `H_msg` and
//! `PRF_msg` (FIPS 205 §11.2.2).

use alloc::vec::Vec;
use crate::util::{array_at, byte_at, copy_at, u64_at};

const K: [u64; 80] = [
    0x428a_2f98_d728_ae22, 0x7137_4491_23ef_65cd, 0xb5c0_fbcf_ec4d_3b2f, 0xe9b5_dba5_8189_dbbc,
    0x3956_c25b_f348_b538, 0x59f1_11f1_b605_d019, 0x923f_82a4_af19_4f9b, 0xab1c_5ed5_da6d_8118,
    0xd807_aa98_a303_0242, 0x1283_5b01_4570_6fbe, 0x2431_85be_4ee4_b28c, 0x550c_7dc3_d5ff_b4e2,
    0x72be_5d74_f27b_896f, 0x80de_b1fe_3b16_96b1, 0x9bdc_06a7_25c7_1235, 0xc19b_f174_cf69_2694,
    0xe49b_69c1_9ef1_4ad2, 0xefbe_4786_384f_25e3, 0x0fc1_9dc6_8b8c_d5b5, 0x240c_a1cc_77ac_9c65,
    0x2de9_2c6f_592b_0275, 0x4a74_84aa_6ea6_e483, 0x5cb0_a9dc_bd41_fbd4, 0x76f9_88da_8311_53b5,
    0x983e_5152_ee66_dfab, 0xa831_c66d_2db4_3210, 0xb003_27c8_98fb_213f, 0xbf59_7fc7_beef_0ee4,
    0xc6e0_0bf3_3da8_8fc2, 0xd5a7_9147_930a_a725, 0x06ca_6351_e003_826f, 0x1429_2967_0a0e_6e70,
    0x27b7_0a85_46d2_2ffc, 0x2e1b_2138_5c26_c926, 0x4d2c_6dfc_5ac4_2aed, 0x5338_0d13_9d95_b3df,
    0x650a_7354_8baf_63de, 0x766a_0abb_3c77_b2a8, 0x81c2_c92e_47ed_aee6, 0x9272_2c85_1482_353b,
    0xa2bf_e8a1_4cf1_0364, 0xa81a_664b_bc42_3001, 0xc24b_8b70_d0f8_9791, 0xc76c_51a3_0654_be30,
    0xd192_e819_d6ef_5218, 0xd699_0624_5565_a910, 0xf40e_3585_5771_202a, 0x106a_a070_32bb_d1b8,
    0x19a4_c116_b8d2_d0c8, 0x1e37_6c08_5141_ab53, 0x2748_774c_df8e_eb99, 0x34b0_bcb5_e19b_48a8,
    0x391c_0cb3_c5c9_5a63, 0x4ed8_aa4a_e341_8acb, 0x5b9c_ca4f_7763_e373, 0x682e_6ff3_d6b2_b8a3,
    0x748f_82ee_5def_b2fc, 0x78a5_636f_4317_2f60, 0x84c8_7814_a1f0_ab72, 0x8cc7_0208_1a64_39ec,
    0x90be_fffa_2363_1e28, 0xa450_6ceb_de82_bde9, 0xbef9_a3f7_b2c6_7915, 0xc671_78f2_e372_532b,
    0xca27_3ece_ea26_619c, 0xd186_b8c7_21c0_c207, 0xeada_7dd6_cde0_eb1e, 0xf57d_4f7f_ee6e_d178,
    0x06f0_67aa_7217_6fba, 0x0a63_7dc5_a2c8_98a6, 0x113f_9804_bef9_0dae, 0x1b71_0b35_131c_471b,
    0x28db_77f5_2304_7d84, 0x32ca_ab7b_40c7_2493, 0x3c9e_be0a_15c9_bebc, 0x431d_67c4_9c10_0d4c,
    0x4cc5_d4be_cb3e_42b6, 0x597f_299c_fc65_7e2a, 0x5fcb_6fab_3ad6_faec, 0x6c44_198c_4a47_5817,
];

/// The initial hash value of SHA-512.
pub const H0: [u64; 8] = [
    0x6a09_e667_f3bc_c908, 0xbb67_ae85_84ca_a73b, 0x3c6e_f372_fe94_f82b, 0xa54f_f53a_5f1d_36f1,
    0x510e_527f_ade6_82d1, 0x9b05_688c_2b3e_6c1f, 0x1f83_d9ab_fb41_bd6b, 0x5be0_cd19_137e_2179,
];

#[inline]
fn load_be64(data: &[u8], off: usize) -> u64 {
    u64::from_be_bytes(array_at::<8>(data, off))
}

/// The message schedule W[0..80] for the block at `data[off..off + 128]`.
#[inline]
fn schedule(data: &[u8], off: usize) -> [u64; 80] {
    let mut w = [0u64; 80];
    let mut i: usize = 0;
    while i < 16 {
        let word = load_be64(data, off.saturating_add(i.saturating_mul(8)));
        if let Some(slot) = w.get_mut(i) {
            *slot = word;
        }
        i = i.saturating_add(1);
    }
    while i < 80 {
        let x = u64_at(&w, i.saturating_sub(15));
        let y = u64_at(&w, i.saturating_sub(2));
        let s0 = x.rotate_right(1) ^ x.rotate_right(8) ^ (x >> 7);
        let s1 = y.rotate_right(19) ^ y.rotate_right(61) ^ (y >> 6);
        let word = u64_at(&w, i.saturating_sub(16)).wrapping_add(s0).wrapping_add(u64_at(&w, i.saturating_sub(7))).wrapping_add(s1);
        if let Some(slot) = w.get_mut(i) {
            *slot = word;
        }
        i = i.saturating_add(1);
    }
    w
}

/// The SHA-512 compression function on the block at `data[off..off + 128]`.
/// With the opt-in `hw-sha2` feature, on a CPU that has the `ARMv8.2`
/// SHA-512 instructions, the result comes from [`hw`]; otherwise from
/// [`compress_portable`].
#[cfg(not(all(feature = "platform-sha2", any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little", not(target_vendor = "apple"))))))]
#[inline]
#[must_use]
pub fn compress(state: &[u64; 8], data: &[u8], off: usize) -> [u64; 8] {
    #[cfg(all(feature = "hw-sha2", target_arch = "aarch64", target_endian = "little"))]
    {
        if let Some(out) = hw::compress(state, data, off) {
            return out;
        }
    }
    compress_portable(state, data, off)
}

/// The compression function in portable code, as FIPS 180-4 writes it.
///
/// # Panics
///
/// If `data` has no 128-byte block at `off`.
#[inline]
#[allow(clippy::many_single_char_names, reason = "the working variables a..h of FIPS 180-4")]
#[must_use]
pub fn compress_portable(state: &[u64; 8], data: &[u8], off: usize) -> [u64; 8] {
    assert!(off.saturating_add(128) <= data.len(), "the block runs past the end of the data");
    let w = schedule(data, off);
    let mut a = state[0];
    let mut b = state[1];
    let mut c = state[2];
    let mut d = state[3];
    let mut e = state[4];
    let mut f = state[5];
    let mut g = state[6];
    let mut h = state[7];
    let mut i: usize = 0;
    while i < 80 {
        let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
        let ch = (e & f) ^ (!e & g);
        let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(u64_at(&K, i)).wrapping_add(u64_at(&w, i));
        let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
        i = i.saturating_add(1);
    }
    [
        state[0].wrapping_add(a),
        state[1].wrapping_add(b),
        state[2].wrapping_add(c),
        state[3].wrapping_add(d),
        state[4].wrapping_add(e),
        state[5].wrapping_add(f),
        state[6].wrapping_add(g),
        state[7].wrapping_add(h),
    ]
}

/// Append the SHA-512 padding to `msg`, for a message whose first `pre`
/// bytes (a multiple of 128) have already been compressed: 0x80, zeros up to
/// 112 mod 128, then the bit length of the whole message, `pre + msg.len()`,
/// as a 128-bit big-endian integer.
fn pad(msg: &[u8], pre: usize) -> Vec<u8> {
    let mut p: Vec<u8> = Vec::new();
    p.extend_from_slice(msg);
    p.push(0x80);
    while p.len() % 128 != 112 {
        p.push(0);
    }
    let bitlen = (pre.saturating_add(msg.len()) as u128).wrapping_mul(8);
    p.extend_from_slice(&bitlen.to_be_bytes());
    p
}

/// The big-endian serialisation of a hash state.
#[must_use]
pub fn digest(state: &[u64; 8]) -> [u8; 64] {
    let mut out = [0u8; 64];
    let mut i: usize = 0;
    while i < 8 {
        copy_at(&mut out, i.saturating_mul(8), &u64_at(state, i).to_be_bytes());
        i = i.saturating_add(1);
    }
    out
}

/// SHA-512 of `X ‖ msg`, given the state `state` reached after compressing
/// the `pre` bytes of `X` (a multiple of 128).
/// Whole blocks are compressed straight from `msg`; only what is left over
/// (under 128 bytes) is copied, together with the padding.
#[cfg(not(all(feature = "platform-sha2", any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little")))))]
#[must_use]
pub fn sha512_from(state: &[u64; 8], pre: usize, msg: &[u8]) -> [u8; 64] {
    let mut st = *state;
    let mut off: usize = 0;
    while off.saturating_add(128) <= msg.len() {
        st = compress(&st, msg, off);
        off = off.saturating_add(128);
    }
    let p = pad(crate::util::bytes_at(msg, off, msg.len().saturating_sub(off)), pre.saturating_add(off));
    let mut o: usize = 0;
    while o < p.len() {
        st = compress(&st, &p, o);
        o = o.saturating_add(128);
    }
    digest(&st)
}

#[must_use]
pub fn sha512(msg: &[u8]) -> [u8; 64] {
    sha512_from(&H0, 0, msg)
}

/// HMAC-SHA-512 with a key of at most 128 bytes.
#[must_use]
pub fn hmac_sha512(key: &[u8], msg: &[u8]) -> [u8; 64] {
    let mut inner: Vec<u8> = Vec::new();
    let mut outer: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < 128 {
        let k = if i < key.len() { byte_at(key, i) } else { 0 };
        inner.push(k ^ 0x36);
        outer.push(k ^ 0x5c);
        i = i.saturating_add(1);
    }
    inner.extend_from_slice(msg);
    let ih = sha512(&inner);
    outer.extend_from_slice(&ih);
    sha512(&outer)
}

/// Whether the crate's Arm SHA-512 instruction backend is active.
///
/// With `platform-sha2` on x86-64, RustCrypto selects its backend
/// internally. This Arm-specific probe returns false there regardless
/// of RustCrypto's selection.
#[cfg(feature = "hw-sha2")]
#[must_use]
pub fn hw_active() -> bool {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        hw::arm::available()
    }
    #[cfg(not(all(target_arch = "aarch64", target_endian = "little")))]
    {
        false
    }
}

/// SHA-512 on the ARMv8.2 SHA-512 instructions (FEAT_SHA512).
///
/// Compiled with the opt-in `hw-sha2` feature, like `sha256::hw`, and tested
/// for separately at run time: a CPU may have the SHA-256 instructions and
/// not these. It stands in for one function of the portable code, the
/// compression function, one block at a time. The build with the feature
/// has its own translation and proofs (`lean-hw/`), which show that
///
/// > whenever `hw::compress` returns `Some`, it holds what
/// > [`compress_portable`] returns for the same arguments,
///
/// on the model of the instructions in `lean-hw/Arm.lean`
/// (`lean-hw/Slhdsa/Proofs/Hw512/`). The proofs cover this module except its
/// submodule `arm`, the functions that call the intrinsics.
///
/// The state is held as four vectors of two words, (a, b), (c, d), (e, f),
/// (g, h); each of the forty steps does two rounds.
#[cfg(all(feature = "hw-sha2", target_arch = "aarch64", target_endian = "little"))]
#[allow(unsafe_code)]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
pub(crate) mod hw {
    /// As `sha256::hw`'s `kernel!`: compiled with the SHA-512 instructions
    /// enabled (Rust's target feature `sha3` covers FEAT_SHA512) and inlined.
    macro_rules! kernel {
        ($($item:item)*) => {
            $(
                #[cfg_attr(target_feature = "sha3", inline(always))]
                #[cfg_attr(not(target_feature = "sha3"), inline, target_feature(enable = "neon,sha3"))]
                $item
            )*
        };
    }

    /// The instructions: each function is one to three intrinsics and nothing
    /// else. This is the only code of this module Aeneas does not translate;
    /// the proofs take the meaning of these functions from the definitions in
    /// `lean-hw/Slhdsa/FunsExternal.lean`.
    #[allow(unused_unsafe)]
    pub(crate) mod arm {
        use core::arch::aarch64::*;

        /// Two 64-bit words; word 0 is the lower lane.
        pub type V = uint64x2_t;

        /// Whether this CPU has the SHA-512 instructions: as
        /// `sha256::hw::arm::available`, for `neon` and `sha3`.
        #[inline]
        pub fn available() -> bool {
            #[cfg(any(target_os = "none", all(target_feature = "neon", target_feature = "sha3")))]
            {
                cfg!(all(target_feature = "neon", target_feature = "sha3"))
            }
            #[cfg(not(any(target_os = "none", all(target_feature = "neon", target_feature = "sha3"))))]
            {
                std::arch::is_aarch64_feature_detected!("neon") && std::arch::is_aarch64_feature_detected!("sha3")
            }
        }

        // SAFETY, for every function below: the caller has established that
        // the CPU has `neon` and `sha3` (see `kernel!`). The functions that
        // touch memory check their bounds first, and NEON loads and stores
        // have no alignment requirement.
        kernel! {
            /// The words `w[at..at + 2]`.
            pub fn load_words(w: &[u64], at: usize) -> V {
                assert!(w.len() >= 2 && at <= w.len() - 2);
                unsafe { vld1q_u64(w.as_ptr().add(at)) }
            }

            /// The words of `a` followed by the words of `b`.
            #[cfg(any(test, not(all(feature = "platform-sha2", target_arch = "aarch64", target_endian = "little", not(target_vendor = "apple")))))]
            pub fn store_words(a: V, b: V) -> [u64; 4] {
                let mut out = [0u64; 4];
                unsafe {
                    vst1q_u64(out.as_mut_ptr(), a);
                    vst1q_u64(out.as_mut_ptr().add(2), b);
                }
                out
            }

            /// The bytes `b[at..at + 16]` as two big-endian words.
            pub fn load_be(b: &[u8], at: usize) -> V {
                assert!(b.len() >= 16 && at <= b.len() - 16);
                unsafe { vreinterpretq_u64_u8(vrev64q_u8(vld1q_u8(b.as_ptr().add(at)))) }
            }

            /// Word-wise sum modulo 2^64.
            pub fn add(a: V, b: V) -> V {
                unsafe { vaddq_u64(a, b) }
            }

            /// `[a[1], b[0]]`.
            pub fn ext1(a: V, b: V) -> V {
                unsafe { vextq_u64(a, b, 1) }
            }

            /// `SHA512H`: the sums of two rounds that reach `e`.
            pub fn sha512h(sum: V, fg: V, de: V) -> V {
                unsafe { vsha512hq_u64(sum, fg, de) }
            }

            /// `SHA512H2`: the two new values of `a`.
            pub fn sha512h2(t: V, cd: V, ab: V) -> V {
                unsafe { vsha512h2q_u64(t, cd, ab) }
            }

            /// `SHA512SU0`: the first part of two new schedule words.
            pub fn sha512su0(w0_1: V, w2_3: V) -> V {
                unsafe { vsha512su0q_u64(w0_1, w2_3) }
            }

            /// `SHA512SU1`: two new schedule words.
            pub fn sha512su1(s: V, w14_15: V, w9_10: V) -> V {
                unsafe { vsha512su1q_u64(s, w14_15, w9_10) }
            }
        }
    }

    /// The compression function on the block at `data[off..off + 128]`, or
    /// `None` if this CPU lacks the instructions. Linux AArch64 with
    /// `platform-sha2` uses `sha2-platform`'s compression instead.
    #[cfg(not(all(feature = "platform-sha2", target_arch = "aarch64", target_endian = "little", not(target_vendor = "apple"))))]
    #[inline]
    #[allow(unused_unsafe)]
    pub fn compress(state: &[u64; 8], data: &[u8], off: usize) -> Option<[u64; 8]> {
        if !arm::available() {
            return None;
        }
        // The same bounds check, so the same panic, as the portable code.
        assert!(off.saturating_add(128) <= data.len(), "the block runs past the end of the data");
        let mut block = [0u8; 128];
        block.copy_from_slice(&data[off..off + 128]);
        // SAFETY: `neon` and `sha3` were detected just above.
        Some(unsafe { compress_block(state, &block) })
    }

    kernel! {
        /// Forty steps of two rounds. `ab`, `cd`, `ef`, `gh` hold the working
        /// variables in pairs, `m` the eight most recent schedule vectors.
        #[cfg(not(all(feature = "platform-sha2", target_arch = "aarch64", target_endian = "little", not(target_vendor = "apple"))))]
        fn compress_block(state: &[u64; 8], block: &[u8; 128]) -> [u64; 8] {
            let ab0 = arm::load_words(state, 0);
            let cd0 = arm::load_words(state, 2);
            let ef0 = arm::load_words(state, 4);
            let gh0 = arm::load_words(state, 6);
            let mut m = [
                arm::load_be(block, 0),
                arm::load_be(block, 16),
                arm::load_be(block, 32),
                arm::load_be(block, 48),
                arm::load_be(block, 64),
                arm::load_be(block, 80),
                arm::load_be(block, 96),
                arm::load_be(block, 112),
            ];
            let mut ab = ab0;
            let mut cd = cd0;
            let mut ef = ef0;
            let mut gh = gh0;
            let mut i = 0;
            while i < 40 {
                // Rounds 2i, 2i + 1 on W[2i..2i + 2] + K[2i..2i + 2].
                let wk = arm::add(m[i % 8], arm::load_words(&super::K, 2 * i));
                let sum = arm::add(arm::ext1(wk, wk), gh);
                let t = arm::sha512h(sum, arm::ext1(ef, gh), arm::ext1(cd, ef));
                let ab2 = arm::sha512h2(t, cd, ab);
                let ef2 = arm::add(cd, t);
                gh = ef;
                ef = ef2;
                cd = ab;
                ab = ab2;
                // W[2i + 16..2i + 18], needed from step i + 8 on.
                if i < 32 {
                    m[i % 8] = arm::sha512su1(
                        arm::sha512su0(m[i % 8], m[(i + 1) % 8]),
                        m[(i + 7) % 8],
                        arm::ext1(m[(i + 4) % 8], m[(i + 5) % 8]),
                    );
                }
                i += 1;
            }
            let lo = arm::store_words(arm::add(ab, ab0), arm::add(cd, cd0));
            let hi = arm::store_words(arm::add(ef, ef0), arm::add(gh, gh0));
            [lo[0], lo[1], lo[2], lo[3], hi[0], hi[1], hi[2], hi[3]]
        }
    }
}

/// SHA-512 compression using RustCrypto's runtime-selected x86-64 backend.
#[cfg(all(feature = "platform-sha2", any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little", not(target_vendor = "apple")))))]
///
/// # Panics
///
/// If `data` has no 128-byte block at `off`.
#[inline]
#[must_use]
pub fn compress(state: &[u64; 8], data: &[u8], off: usize) -> [u64; 8] {
    assert!(off.saturating_add(128) <= data.len(), "the block runs past the end of the data");
    let block = array_at::<128>(data, off);
    let mut out = *state;
    #[cfg(target_arch = "x86_64")]
    stream::remainder(&mut out, core::slice::from_ref(&block));
    #[cfg(not(target_arch = "x86_64"))]
    sha2_platform::block_api::compress512(&mut out, core::slice::from_ref(&block));
    out
}

/// Continue a SHA-512 hash from a block boundary, submitting all complete
/// message blocks to the runtime-selected backend in one call.
#[cfg(all(feature = "platform-sha2", any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little"))))]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
pub fn sha512_from(state: &[u64; 8], pre: usize, msg: &[u8]) -> [u8; 64] {
    let mut st = *state;
    let (blocks, tail) = msg.as_chunks::<128>();
    let padded_prefix = pre + blocks.len() * 128;
    #[cfg(target_arch = "x86_64")]
    let blocks = stream::prefix(&mut st, blocks);
    #[cfg(target_arch = "x86_64")]
    stream::remainder(&mut st, blocks);
    #[cfg(not(target_arch = "x86_64"))]
    sha2_platform::block_api::compress512(&mut st, blocks);
    let padding = pad(tail, padded_prefix);
    let (final_blocks, remainder) = padding.as_chunks::<128>();
    debug_assert!(remainder.is_empty());
    #[cfg(target_arch = "x86_64")]
    stream::remainder(&mut st, final_blocks);
    #[cfg(not(target_arch = "x86_64"))]
    sha2_platform::block_api::compress512(&mut st, final_blocks);
    digest(&st)
}

#[cfg(all(feature = "platform-sha2", target_arch = "x86_64", target_feature = "sse2"))]
#[allow(unsafe_code)]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
pub(crate) mod x86;

#[cfg(all(feature = "platform-sha2", target_arch = "aarch64", target_endian = "little"))]
#[allow(unsafe_code)]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
#[allow(clippy::needless_range_loop, clippy::explicit_counter_loop, clippy::chunks_exact_to_as_chunks, clippy::manual_is_multiple_of, clippy::manual_div_ceil, clippy::unnecessary_sort_by, reason = "kept in the form the pinned translations were extracted from (scripts/check-platform-proof.sh): Aeneas does not translate the iterator adapters or `as_chunks` loops clippy suggests (aeneas-issues/)")]
pub(crate) mod paired;

#[cfg(all(feature = "platform-sha2", any(all(target_arch = "x86_64", target_feature = "sse2"), all(target_arch = "aarch64", target_endian = "little"))))]
#[allow(unsafe_code)]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
#[allow(clippy::needless_range_loop, clippy::explicit_counter_loop, clippy::chunks_exact_to_as_chunks, clippy::manual_is_multiple_of, clippy::manual_div_ceil, clippy::unnecessary_sort_by, reason = "kept in the form the pinned translations were extracted from (scripts/check-platform-proof.sh): Aeneas does not translate the iterator adapters or `as_chunks` loops clippy suggests (aeneas-issues/)")]
pub(crate) mod parents;

#[cfg(all(feature = "platform-sha2", target_arch = "x86_64", target_feature = "sse2"))]
#[allow(unsafe_code)]
#[allow(clippy::arithmetic_side_effects, clippy::indexing_slicing, clippy::cast_possible_truncation, clippy::pedantic, clippy::undocumented_unsafe_blocks, clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::unreachable, clippy::cast_lossless, reason = "opt-in backend not yet converted to the strict lint set (its unsafe blocks are covered by one SAFETY comment per kernel group); see rust/Cargo.toml [lints]")]
mod stream;
