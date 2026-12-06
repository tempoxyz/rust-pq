//! `prof <set> <keygen|sign|verify> <iterations>`: one operation of one set in a loop.
use std::hint::black_box;
macro_rules! go {
    ($set:ident, $op:expr, $n:expr) => {{
        use slhdsa::$set::{api, params::*};
        let seeds = [42u8; SEED_BYTES];
        let mut sk = [0; SK_BYTES];
        let mut pk = [0; PK_BYTES];
        api::keygen(&seeds, &mut sk, &mut pk);
        let msg = [17u8; 32];
        let sig = api::sign_deterministic(&msg, b"", &sk).unwrap();
        let t = std::time::Instant::now();
        for _ in 0..$n {
            match $op {
                "keygen" => api::keygen(black_box(&seeds), &mut sk, &mut pk),
                "sign" => { black_box(api::sign_deterministic(black_box(&msg), b"", &sk)); }
                _ => assert!(api::verify(&msg, black_box(&sig), b"", &pk)),
            }
        }
        println!("{} {} {:.1} us", stringify!($set), $op, t.elapsed().as_nanos() as f64 / $n as f64 / 1000.0);
    }};
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let n: u32 = a[3].parse().unwrap();
    let op = a[2].as_str();
    match a[1].as_str() {
        "sha2_128s" => go!(sha2_128s, op, n), "sha2_128f" => go!(sha2_128f, op, n),
        "sha2_192s" => go!(sha2_192s, op, n), "sha2_192f" => go!(sha2_192f, op, n),
        "sha2_256s" => go!(sha2_256s, op, n), "sha2_256f" => go!(sha2_256f, op, n),
        "shake_128s" => go!(shake_128s, op, n), "shake_128f" => go!(shake_128f, op, n),
        "shake_192s" => go!(shake_192s, op, n), "shake_192f" => go!(shake_192f, op, n),
        "shake_256s" => go!(shake_256s, op, n), _ => go!(shake_256f, op, n),
    }
}
