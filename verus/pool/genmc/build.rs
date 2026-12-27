//! Extract the non-test part of rust/src/pool.rs into OUT_DIR/pool.rs, with
//! the spin bounds turned into per-scenario constants. Every rewrite must match
//! exactly once, so the harness fails to build if pool.rs drifts.
use std::{env, fs, path::Path};

const REWRITES: &[(&str, &str)] = &[
    ("#![allow(unsafe_code)]\n", ""),
    ("use alloc::sync::Arc;", "use std::sync::Arc;"),
    ("use alloc::vec::Vec;", "use std::vec::Vec;"),
    ("alloc::format!", "format!"),
    // GenMC cannot run the futex condvar in std; use the model in common.rs.
    (
        "use std::sync::{Condvar, Mutex, OnceLock};",
        "use crate::sync::{Condvar, Mutex};\nuse std::sync::OnceLock;",
    ),
    (
        "const WORKER_SPIN_ITERS: u32 = 1024;",
        "const WORKER_SPIN_ITERS: u32 = crate::WORKER_SPIN;",
    ),
    (
        "const JOIN_SPIN_ITERS: u32 = 256;",
        "const JOIN_SPIN_ITERS: u32 = crate::JOIN_SPIN;",
    ),
    // Scrubbing only touches the worker's own stack; skip zeroize under GenMC.
    ("    use zeroize::Zeroize;\n", ""),
    ("    scratch.zeroize();", "    core::hint::black_box(&mut scratch);"),
];

// Mutants that each remove one ordering edge; GenMC must reject every one.
const MUTANTS: &[(&str, &str)] = &[
    (
        "slot.state.swap(WORK_PENDING, Ordering::AcqRel)",
        "slot.state.swap(WORK_PENDING, Ordering::Relaxed)",
    ),
    (
        "let s = slot.state.load(Ordering::Acquire);",
        "let s = slot.state.load(Ordering::Relaxed);",
    ),
    (
        "pool.remaining.fetch_sub(2, Ordering::SeqCst)",
        "pool.remaining.fetch_sub(2, Ordering::Relaxed)",
    ),
    (
        "let state = self.pool.remaining.load(Ordering::Acquire);",
        "let state = self.pool.remaining.load(Ordering::Relaxed);",
    ),
    (
        "self.pool.busy.store(false, Ordering::Release);",
        "self.pool.busy.store(false, Ordering::Relaxed);",
    ),
    (
        ".compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)",
        ".compare_exchange(false, true, Ordering::Relaxed, Ordering::Relaxed)",
    ),
];

fn replace_once(src: &str, from: &str, to: &str) -> String {
    assert_eq!(src.matches(from).count(), 1, "pool.rs drifted: {from:?}");
    src.replacen(from, to, 1)
}

fn main() {
    let pool = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../rust/src/pool.rs");
    println!("cargo:rerun-if-changed={}", pool.display());
    println!("cargo:rerun-if-env-changed=POOL_GENMC_MUTANT");
    let full = fs::read_to_string(&pool).unwrap();
    let mut src: String = full
        .split("\n#[cfg(test)]\nmod tests {")
        .next()
        .unwrap()
        .lines()
        .filter(|l| !l.starts_with("//!"))
        .map(|l| format!("{l}\n"))
        .collect();
    for (from, to) in REWRITES {
        src = replace_once(&src, from, to);
    }
    if let Ok(m) = env::var("POOL_GENMC_MUTANT") {
        let (from, to) = MUTANTS[m.parse::<usize>().unwrap()];
        src = replace_once(&src, from, to);
    }
    let out = Path::new(&env::var("OUT_DIR").unwrap()).join("pool.rs");
    fs::write(out, src).unwrap();
}
