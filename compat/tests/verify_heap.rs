//! Verifying a message must not copy it: the peak heap use of verify, multipart_verify and
//! try_verify_with_context may not grow with the message length.
//!
//! This test binary's allocator counts the bytes allocated and not yet freed and records the
//! highest count. Each set verifies a 1 MiB message, whole and split across hash-block
//! boundaries (with empty parts); the peak above the starting count must stay within a bound
//! far below the message length. The verifier must still refuse a changed message or context.

use slh_dsa::signature::{MultipartVerifier, Verifier};
use slh_dsa::{ParameterSet, SigningKey};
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
    // realloc is the default (allocate, copy, free), so a growing block counts twice while copied.
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

const MSG: usize = 1 << 20;
/// Fixed-size allocations only (digest, MGF1 seed and output, per-layer scratch).
const BOUND: usize = 16 * 1024;

/// The peak heap use of f above what was live when it started.
fn peak_during(f: impl FnOnce()) -> usize {
    let base = LIVE.load(Ordering::SeqCst);
    PEAK.store(base, Ordering::SeqCst);
    f();
    PEAK.load(Ordering::SeqCst) - base
}

fn check<P: ParameterSet>(name: &str, n: usize) {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let seeds: Vec<u8> = (0..3 * n).map(|i| (i as u8).wrapping_mul(0x9d) ^ 0x3c).collect();
    let key = SigningKey::<P>::slh_keygen_internal(&seeds[..n], &seeds[n..2 * n], &seeds[2 * n..]);
    let vk = key.as_ref();
    let msg: Vec<u8> = (0..MSG).map(|i| (i.wrapping_mul(7) ^ (i >> 8)) as u8).collect();
    let sig = key.try_sign_with_context(&msg, &[], None).unwrap();
    let sig_ctx = key.try_sign_with_context(&msg, b"context", None).unwrap();
    let parts: [&[u8]; 6] = [&msg[..0], &msg[..63], &msg[63..129], &msg[129..129], &msg[129..700_001], &msg[700_001..]];
    let whole = peak_during(|| vk.verify(&msg, &sig).unwrap());
    let split = peak_during(|| vk.multipart_verify(&parts, &sig).unwrap());
    let ctx = peak_during(|| vk.try_verify_with_context(&msg, b"context", &sig_ctx).unwrap());
    println!("{name}: peak heap verifying 1 MiB: verify {whole} B, multipart_verify {split} B, try_verify_with_context {ctx} B");
    assert!(
        whole <= BOUND && split <= BOUND && ctx <= BOUND,
        "{name}: verifying a {MSG}-byte message used verify {whole} B, multipart_verify {split} B, try_verify_with_context {ctx} B of heap (bound {BOUND} B)"
    );
    assert!(vk.multipart_verify(&[&msg[..MSG - 1]], &sig).is_err(), "{name}: shortened message accepted");
    assert!(vk.multipart_verify(&[&msg[..1000], &msg[999..]], &sig).is_err(), "{name}: changed message accepted");
    assert!(vk.try_verify_with_context(&msg, b"contexT", &sig_ctx).is_err(), "{name}: changed context accepted");
}

#[test]
fn sha2_128s() { check::<slh_dsa::Sha2_128s>("SHA2-128s", 16) }
#[test]
fn sha2_128f() { check::<slh_dsa::Sha2_128f>("SHA2-128f", 16) }
#[test]
fn sha2_192s() { check::<slh_dsa::Sha2_192s>("SHA2-192s", 24) }
#[test]
fn sha2_192f() { check::<slh_dsa::Sha2_192f>("SHA2-192f", 24) }
#[test]
fn sha2_256s() { check::<slh_dsa::Sha2_256s>("SHA2-256s", 32) }
#[test]
fn sha2_256f() { check::<slh_dsa::Sha2_256f>("SHA2-256f", 32) }
#[test]
fn shake_128s() { check::<slh_dsa::Shake128s>("SHAKE-128s", 16) }
#[test]
fn shake_128f() { check::<slh_dsa::Shake128f>("SHAKE-128f", 16) }
#[test]
fn shake_192s() { check::<slh_dsa::Shake192s>("SHAKE-192s", 24) }
#[test]
fn shake_192f() { check::<slh_dsa::Shake192f>("SHAKE-192f", 24) }
#[test]
fn shake_256s() { check::<slh_dsa::Shake256s>("SHAKE-256s", 32) }
#[test]
fn shake_256f() { check::<slh_dsa::Shake256f>("SHAKE-256f", 32) }
