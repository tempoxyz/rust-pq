//! Signing a message must not copy it: the peak heap use of sign, sign_deterministic and
//! slh_sign may not grow with the message length.
//!
//! This test binary's allocator counts the bytes allocated and not yet freed and records the
//! highest count. Each set signs a 1 MiB message and an empty one with a context; the peak for
//! 1 MiB may exceed the peak for the empty message by at most a bound far below the message
//! length. The signatures must agree where they should and verify.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);
/// One set at a time: the counts are shared by the whole binary.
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
/// Growth allowed from the empty message to 1 MiB.
const BOUND: usize = 16 * 1024;
const CTX: &[u8] = b"context";

/// The result of f and its peak heap use above what was live when it started.
fn peak_during<T>(f: impl FnOnce() -> T) -> (T, usize) {
    let base = LIVE.load(Ordering::SeqCst);
    PEAK.store(base, Ordering::SeqCst);
    let out = f();
    (out, PEAK.load(Ordering::SeqCst) - base)
}

macro_rules! sign_heap_tests {
    ($($name:ident;)*) => {$(
        #[test]
        fn $name() {
            use slhdsa::$name as s;
            use s::params::{N, PK_BYTES, SEED_BYTES, SK_BYTES};
            let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
            let name = stringify!($name);
            let seeds: [u8; SEED_BYTES] = core::array::from_fn(|i| (i as u8).wrapping_mul(0x9d) ^ 0x3c);
            let (mut sk, mut pk) = ([0u8; SK_BYTES], [0u8; PK_BYTES]);
            s::keygen(&seeds, &mut sk, &mut pk);
            let addrnd: [u8; N] = core::array::from_fn(|i| (i as u8) ^ 0xa5);
            let msg: Vec<u8> = (0..MSG).map(|i| (i.wrapping_mul(7) ^ (i >> 8)) as u8).collect();

            let (_, e_sign) = peak_during(|| s::sign(&[], CTX, &sk, &addrnd).unwrap());
            let (_, e_det) = peak_during(|| s::sign_deterministic(&[], CTX, &sk).unwrap());
            let (_, e_slh) = peak_during(|| s::slh_sign(&[], CTX, &sk, &addrnd).unwrap());
            let (hedged, sign) = peak_during(|| s::sign(&msg, CTX, &sk, &addrnd).unwrap());
            let (det, sign_det) = peak_during(|| s::sign_deterministic(&msg, CTX, &sk).unwrap());
            let (slh, slh_sign) = peak_during(|| s::slh_sign(&msg, CTX, &sk, &addrnd).unwrap());
            println!(
                "{name}: peak heap signing: empty: sign {e_sign} B, sign_deterministic {e_det} B, slh_sign {e_slh} B; 1 MiB: sign {sign} B, sign_deterministic {sign_det} B, slh_sign {slh_sign} B"
            );
            assert!(
                sign <= e_sign + BOUND && sign_det <= e_det + BOUND && slh_sign <= e_slh + BOUND,
                "{name}: signing a {MSG}-byte message used sign {sign} B, sign_deterministic {sign_det} B, slh_sign {slh_sign} B of heap; an empty message sign {e_sign} B, sign_deterministic {e_det} B, slh_sign {e_slh} B (allowed growth {BOUND} B)"
            );
            assert!(slh == hedged, "{name}: slh_sign and sign differ for the same randomness");
            assert!(s::verify(&msg, &hedged, CTX, &pk), "{name}: hedged signature does not verify");
            assert!(s::verify(&msg, &det, CTX, &pk), "{name}: deterministic signature does not verify");
            assert!(!s::verify(&msg[..MSG - 1], &hedged, CTX, &pk), "{name}: shortened message accepted");
            assert!(!s::verify(&msg, &hedged, b"other", &pk), "{name}: other context accepted");
        }
    )*};
}

sign_heap_tests! {
    sha2_128s;
    sha2_128f;
    sha2_192s;
    sha2_192f;
    sha2_256s;
    sha2_256f;
    shake_128s;
    shake_128f;
    shake_192s;
    shake_192f;
    shake_256s;
    shake_256f;
}
