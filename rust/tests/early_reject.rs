//! Verification rejects a malformed signature or context before reading the
//! message: no copy of the message is allocated, and HashSLH-DSA does not
//! hash it.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Mutex;

static WATCHING: AtomicBool = AtomicBool::new(false);
static LARGEST: AtomicUsize = AtomicUsize::new(0);
static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());

struct Counting;

// SAFETY: every call is passed on to the system allocator unchanged.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if WATCHING.load(Ordering::Relaxed) {
            LARGEST.fetch_max(layout.size(), Ordering::Relaxed);
        }
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        if WATCHING.load(Ordering::Relaxed) {
            LARGEST.fetch_max(new_size, Ordering::Relaxed);
        }
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

fn largest_allocation<T>(f: impl FnOnce() -> T) -> (T, usize) {
    LARGEST.store(0, Ordering::Relaxed);
    WATCHING.store(true, Ordering::Relaxed);
    let out = std::hint::black_box(f());
    WATCHING.store(false, Ordering::Relaxed);
    (out, LARGEST.load(Ordering::Relaxed))
}

const MESSAGE_BYTES: usize = 4 << 20;

macro_rules! pure_rejects_early {
    ($($set:ident),*) => {$(
        #[test]
        fn $set() {
            use slhdsa::$set::{api, params::{PK_BYTES, SIG_BYTES}};
            let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
            let msg = vec![0x5au8; MESSAGE_BYTES];
            let pk = [7u8; PK_BYTES];
            let ctx = [1u8; 8];
            for len in [0, 1, SIG_BYTES - 1, SIG_BYTES + 1] {
                let sig = vec![3u8; len];
                let (ok, largest) = largest_allocation(|| api::verify(&msg, &sig, &ctx, &pk));
                assert!(!ok, "{}: accepted a {len}-byte signature", stringify!($set));
                assert!(largest < MESSAGE_BYTES,
                    "{}: allocated {largest} bytes before rejecting a {len}-byte signature",
                    stringify!($set));
            }
            let sig = vec![3u8; SIG_BYTES];
            let (ok, largest) = largest_allocation(|| api::verify(&msg, &sig, &[0u8; 256], &pk));
            assert!(!ok);
            assert!(largest < MESSAGE_BYTES,
                "{}: allocated {largest} bytes before rejecting a 256-byte context", stringify!($set));
        }
    )*};
}

mod pure {
    use super::*;
    pure_rejects_early!(sha2_128s, sha2_128f, sha2_192s, sha2_192f, sha2_256s, sha2_256f,
        shake_128s, shake_128f, shake_192s, shake_192f, shake_256s, shake_256f);
}

#[cfg(feature = "platform-sha2")]
#[test]
fn prehash_rejects_wrong_signature_length_without_hashing() {
    use slhdsa::prehash::{sha2_128s, shake_256f, PreHash};
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let msg = vec![0x5au8; 16 << 20];
    use std::time::Instant;
    let started = Instant::now();
    std::hint::black_box(slhdsa::sha256::sha256(&msg));
    let hashing = started.elapsed();
    let started = Instant::now();
    for _ in 0..10 {
        assert!(!sha2_128s::hash_slh_verify(&msg, &[0u8; 1], b"", PreHash::Sha256, &[0u8; 32]));
        assert!(!shake_256f::hash_slh_verify(&msg, &[], b"", PreHash::Shake256, &[0u8; 64]));
    }
    let rejecting = started.elapsed();
    assert!(rejecting * 10 < hashing,
        "20 rejections took {rejecting:?}; hashing the message once takes {hashing:?}");
}
