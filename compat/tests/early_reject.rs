//! Signing and verifying with a context longer than 255 bytes fail before
//! the message parts are joined, so no copy of the message is allocated.

use slh_dsa::signature::Keypair;
use slh_dsa::{ParameterSet, SigningKey};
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

const MESSAGE_BYTES: usize = 4 << 20;

fn check<P: ParameterSet>(name: &str, n: usize) {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let seeds = vec![0x11u8; 3 * n];
    let sk = SigningKey::<P>::slh_keygen_internal(&seeds[..n], &seeds[n..2 * n], &seeds[2 * n..]);
    let vk = sk.verifying_key();
    let sig = sk.try_sign_with_context(b"short", b"", None).unwrap();
    let msg = vec![0x5au8; MESSAGE_BYTES];
    let ctx = [0u8; 256];
    LARGEST.store(0, Ordering::Relaxed);
    WATCHING.store(true, Ordering::Relaxed);
    let result = std::hint::black_box(vk.try_verify_with_context(&msg, &ctx, &sig));
    WATCHING.store(false, Ordering::Relaxed);
    let largest = LARGEST.load(Ordering::Relaxed);
    assert!(result.is_err(), "{name}: accepted a 256-byte context");
    assert!(largest < MESSAGE_BYTES, "{name}: allocated {largest} bytes before rejecting a 256-byte context");

    LARGEST.store(0, Ordering::Relaxed);
    WATCHING.store(true, Ordering::Relaxed);
    let result = std::hint::black_box(sk.try_sign_with_context(&msg, &ctx, None));
    WATCHING.store(false, Ordering::Relaxed);
    let largest = LARGEST.load(Ordering::Relaxed);
    assert!(result.is_err(), "{name}: signed with a 256-byte context");
    assert!(largest < MESSAGE_BYTES, "{name}: allocated {largest} bytes before refusing a 256-byte context");
}

#[test]
fn sha2_128s() {
    check::<slh_dsa::Sha2_128s>("SHA2-128s", 16);
}

#[test]
fn sha2_192f() {
    check::<slh_dsa::Sha2_192f>("SHA2-192f", 24);
}

#[test]
fn sha2_256f() {
    check::<slh_dsa::Sha2_256f>("SHA2-256f", 32);
}

#[test]
fn shake_128f() {
    check::<slh_dsa::Shake128f>("SHAKE-128f", 16);
}
