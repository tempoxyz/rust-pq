//! Time batch verification of `n = 16` SHA-2 signatures made with distinct keys against
//! verifying them one by one. Run pinned to one core to compare the kernels alone:
//! `taskset -c 0 cargo run --release --features parallel --example batch_verify`.
use slhdsa::batch_api::{self, VerifyItem};
use std::{hint::black_box, time::Instant};

macro_rules! run {
    ($set:ident, $batch:ident, $count:expr, $rounds:expr) => {{
        use slhdsa::$set::{api, params::*};
        let mut keys = Vec::new();
        let mut msgs = Vec::new();
        let mut sigs = Vec::new();
        for i in 0..$count {
            let seeds: [u8; SEED_BYTES] = core::array::from_fn(|b| (b * 11 + i * 29 + 3) as u8);
            let mut sk = [0u8; SK_BYTES];
            let mut pk = [0u8; PK_BYTES];
            api::keygen(&seeds, &mut sk, &mut pk);
            let msg = vec![i as u8; 32];
            sigs.push(api::sign_deterministic(&msg, b"", &sk).unwrap());
            msgs.push(msg);
            keys.push(pk);
        }
        let items: Vec<VerifyItem<'_>> =
            (0..$count).map(|i| VerifyItem::new(&msgs[i], &sigs[i], b"", &keys[i])).collect();
        let mut single = u128::MAX;
        let mut batch = u128::MAX;
        for _ in 0..$rounds {
            let begin = Instant::now();
            for i in 0..$count {
                assert!(black_box(api::verify(&msgs[i], &sigs[i], b"", &keys[i])));
            }
            single = single.min(begin.elapsed().as_nanos());
            let begin = Instant::now();
            assert!(black_box(batch_api::$batch(&items)).iter().all(|&ok| ok));
            batch = batch.min(begin.elapsed().as_nanos());
        }
        println!(
            "{},{},{},{},{:.3}",
            stringify!($set),
            $count,
            single / $count as u128,
            batch / $count as u128,
            single as f64 / batch as f64
        );
    }};
}

fn main() {
    println!("set,items,single_ns_per_sig,batch_ns_per_sig,ratio");
    for count in [4usize, 8, 16, 64, 256] {
        run!(sha2_128f, verify_sha2_128f, count, 5);
    }
    for count in [16usize, 64] {
        run!(sha2_128s, verify_sha2_128s, count, 3);
    }
}
