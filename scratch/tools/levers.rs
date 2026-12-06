//! Time plain signing against the top-tree cache with and without layer d-2 precomputed.
use std::{hint::black_box, time::Instant};
macro_rules! go {
    ($set:ident, $n:expr) => {{
        use slhdsa::$set::{api, params::*}; use slhdsa::cache::$set as cache;
        let seeds = [42u8; SEED_BYTES];
        let mut sk = [0; SK_BYTES];
        let mut pk = [0; PK_BYTES];
        api::keygen(&seeds, &mut sk, &mut pk);
        let msgs: Vec<[u8; 32]> = (0..$n).map(|i| [i as u8; 32]).collect();
        let t = Instant::now();
        for m in &msgs { black_box(api::sign_deterministic(m, b"", &sk)); }
        let plain = t.elapsed().as_nanos() / $n as u128;
        let mut c = cache::new(&sk);
        let t = Instant::now();
        for m in &msgs { black_box(cache::sign_deterministic_cached(m, b"", &sk, &c)); }
        let top = t.elapsed().as_nanos() / $n as u128;
        let t = Instant::now();
        cache::precompute_layer_d2(&mut c, &sk);
        let build = t.elapsed().as_nanos();
        let t = Instant::now();
        for m in &msgs { black_box(cache::sign_deterministic_cached(m, b"", &sk, &c)); }
        let both = t.elapsed().as_nanos() / $n as u128;
        let sig = cache::sign_deterministic_cached(&msgs[0], b"", &sk, &c).unwrap();
        assert!(api::verify(&msgs[0], &sig, b"", &pk));
        println!("{:<11} plain {:>9.1} us | top cached {:>9.1} us ({:.2}x) | top+d2 {:>9.1} us ({:.2}x) | d2 build {:>8.1} ms, {} KiB",
            stringify!($set), plain as f64 / 1e3, top as f64 / 1e3, plain as f64 / top as f64,
            both as f64 / 1e3, plain as f64 / both as f64, build as f64 / 1e6, c.memory_bytes() / 1024);
    }};
}
fn main() {
    if std::env::args().nth(1).as_deref() == Some("shakef") { go!(shake_128f, 150); return; }
    if std::env::args().nth(1).as_deref() == Some("sha2f") { go!(sha2_128f, 600); return; }
    if std::env::args().nth(1).as_deref() == Some("f") { go!(sha2_128f, 2000); go!(sha2_192f, 1000); go!(shake_128f, 600); return; }
    go!(sha2_128s, 12); go!(sha2_128f, 200); go!(sha2_192f, 100); go!(sha2_256s, 6);
    go!(shake_128s, 6); go!(shake_128f, 80);
}
