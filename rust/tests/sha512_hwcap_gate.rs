//! On AArch64 with `platform-sha2`, SHA-512 must not run SHA512H when the
//! CPU lacks FEAT_SHA512, even if AT_HWCAP reports SHA3. The regression run uses a CPU
//! without the SHA-512 instructions and a getauxval shim that reports HWCAP_SHA3 only
//! (`tests/support/hwcap_sha3_only.c`: run under `qemu-aarch64 -cpu cortex-a76 -E LD_PRELOAD=...`); on other hosts this checks agreement with
//! the portable compression.

use slhdsa::sha512::{compress, compress_portable, sha512_from};

#[test]
fn sha512_agrees_with_portable_under_any_hwcap() {
    let h0: [u64; 8] = [
        0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
        0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
    ];
    let data: Vec<u8> = (0..384u32).map(|i| (i * 37 + 11) as u8).collect();
    for off in [0usize, 128, 256] {
        assert_eq!(compress(&h0, &data, off), compress_portable(&h0, &data, off));
    }
    for len in [0usize, 1, 111, 112, 127, 128, 200, 384] {
        let mut st = h0;
        let mut off = 0;
        let mut padded = data[..len].to_vec();
        let bitlen = (len as u128) * 8;
        padded.push(0x80);
        while padded.len() % 128 != 112 {
            padded.push(0);
        }
        padded.extend_from_slice(&bitlen.to_be_bytes());
        while off < padded.len() {
            st = compress_portable(&st, &padded, off);
            off += 128;
        }
        assert_eq!(sha512_from(&h0, 0, &data[..len]), slhdsa::sha512::digest(&st), "len {len}");
    }
}
