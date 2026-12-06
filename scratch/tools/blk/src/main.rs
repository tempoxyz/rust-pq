//! Cost of one sequential block of SHA-512, SHA-256 and Keccak (rate 136) in
//! RustCrypto and AWS-LC, from hashing a long message.
use std::hint::black_box;
use std::time::Instant;
fn per_block(blocks: usize, block: usize, mut f: impl FnMut(&[u8])) -> f64 {
    let msg = vec![0x5au8; blocks * block];
    let reps = 200_000_000 / (blocks * block);
    for _ in 0..reps / 10 { f(black_box(&msg)); }
    let t = Instant::now();
    for _ in 0..reps { f(black_box(&msg)); }
    t.elapsed().as_nanos() as f64 / (reps * blocks) as f64
}
fn main() {
    use sha2::Digest;
    for blocks in [10usize, 1000] {
        println!("{blocks} blocks per message, ns per block:");
        println!("  sha512  rustcrypto {:.1}  aws-lc {:.1}",
            per_block(blocks, 128, |m| { black_box(sha2::Sha512::digest(m)); }),
            per_block(blocks, 128, |m| { black_box(aws_lc_rs::digest::digest(&aws_lc_rs::digest::SHA512, m)); }));
        println!("  sha256  rustcrypto {:.1}  aws-lc {:.1}",
            per_block(blocks, 64, |m| { black_box(sha2::Sha256::digest(m)); }),
            per_block(blocks, 64, |m| { black_box(aws_lc_rs::digest::digest(&aws_lc_rs::digest::SHA256, m)); }));
        println!("  keccak  rustcrypto {:.1}  aws-lc {:.1}",
            per_block(blocks, 136, |m| { black_box(sha3::Sha3_256::digest(m)); }),
            per_block(blocks, 136, |m| { black_box(aws_lc_rs::digest::digest(&aws_lc_rs::digest::SHA3_256, m)); }));
    }
}
