//! Verifying a correctly sized signature must not copy the message: the peak heap use of the
//! pure verifier (verify, slh_verify) may not grow with the message length, in every set and
//! in the default build too, where no streaming hash path is compiled in.
//!
//! This test binary's allocator counts the bytes allocated and not yet freed and records the
//! highest count. Each set verifies a 1 MiB message with a valid signature, a changed message
//! and a changed context; the peak above the starting count must stay within a bound far
//! below the message length.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);
/// One test at a time: the counts are shared by the whole binary, and another test's signing
/// would count against this one's verification.
static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());

struct Counting;

// SAFETY: every call is passed on to the system allocator unchanged; only sizes are counted.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let live = LIVE.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
        PEAK.fetch_max(live, Ordering::Relaxed);
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size(), Ordering::Relaxed);
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

const MSG: usize = 1 << 20;
/// Fixed-size allocations only.
const BOUND: usize = 16 * 1024;

/// The result of f and its peak heap use above what was live when it started.
fn peak_during(f: impl FnOnce() -> bool) -> (bool, usize) {
    let base = LIVE.load(Ordering::SeqCst);
    PEAK.store(base, Ordering::SeqCst);
    let ok = f();
    (ok, PEAK.load(Ordering::SeqCst) - base)
}

macro_rules! set {
    ($name:ident) => {
        #[test]
        fn $name() {
            let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
            use slhdsa::$name as s;
            let seeds: Vec<u8> = (0..3 * s::params::N).map(|i| (i as u8).wrapping_mul(0x9d) ^ 0x3c).collect();
            let (mut sk, mut pk) = ([0u8; s::params::SK_BYTES], [0u8; s::params::PK_BYTES]);
            s::keygen(&seeds[..].try_into().unwrap(), &mut sk, &mut pk);
            let msg: Vec<u8> = (0..MSG).map(|i| (i.wrapping_mul(7) ^ (i >> 8)) as u8).collect();
            let sig = s::sign_deterministic(&msg, b"context", &sk).unwrap();
            let (ok, verify) = peak_during(|| s::verify(&msg, &sig, b"context", &pk));
            assert!(ok, "valid signature refused");
            let (ok2, slh_verify) = peak_during(|| s::slh_verify(&msg, &sig, b"context", &pk));
            assert!(ok2, "valid signature refused by slh_verify");
            println!("{}: peak heap verifying 1 MiB: verify {verify} B, slh_verify {slh_verify} B", stringify!($name));
            assert!(
                verify <= BOUND && slh_verify <= BOUND,
                "{}: verifying a {MSG}-byte message used verify {verify} B, slh_verify {slh_verify} B of heap (bound {BOUND} B)",
                stringify!($name)
            );
            assert!(!s::verify(&msg[..MSG - 1], &sig, b"context", &pk), "shortened message accepted");
            assert!(!s::verify(&msg, &sig, b"contexT", &pk), "changed context accepted");
        }
    };
}

set!(sha2_128s);
set!(sha2_128f);
set!(sha2_192s);
set!(sha2_192f);
set!(sha2_256s);
set!(sha2_256f);
set!(shake_128s);
set!(shake_128f);
set!(shake_192s);
set!(shake_192f);
set!(shake_256s);
set!(shake_256f);
