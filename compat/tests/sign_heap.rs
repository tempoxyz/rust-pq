//! Signing a message must not copy it: the peak heap use of sign, try_sign_with_context and
//! multipart_sign may not grow with the message length.
//!
//! This test binary's allocator counts the bytes allocated and not yet freed and records the
//! highest count. Each set signs a 1 MiB message (whole, with a context, and split across
//! hash-block boundaries with empty parts) and an empty one; the peak for 1 MiB may exceed the
//! peak for the empty message by at most a bound far below the message length. The signatures
//! must equal the whole-message signature and verify.

use slh_dsa::signature::{MultipartSigner, Signer, Verifier};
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
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

const MSG: usize = 1 << 20;
/// Growth allowed from the empty message to 1 MiB.
const BOUND: usize = 16 * 1024;

/// The result of f and its peak heap use above what was live when it started.
fn peak_during<T>(f: impl FnOnce() -> T) -> (T, usize) {
    let base = LIVE.load(Ordering::SeqCst);
    PEAK.store(base, Ordering::SeqCst);
    let out = f();
    (out, PEAK.load(Ordering::SeqCst) - base)
}

fn check<P: ParameterSet>(name: &str, n: usize) {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let seeds: Vec<u8> = (0..3 * n).map(|i| (i as u8).wrapping_mul(0x9d) ^ 0x3c).collect();
    let key = SigningKey::<P>::slh_keygen_internal(&seeds[..n], &seeds[n..2 * n], &seeds[2 * n..]);
    let msg: Vec<u8> = (0..MSG).map(|i| (i.wrapping_mul(7) ^ (i >> 8)) as u8).collect();
    let parts: [&[u8]; 6] = [&msg[..0], &msg[..63], &msg[63..129], &msg[129..129], &msg[129..700_001], &msg[700_001..]];

    let (_, empty) = peak_during(|| key.sign(&[]));
    let (_, empty_ctx) = peak_during(|| key.try_sign_with_context(&[], b"context", None).unwrap());
    let (whole, sign) = peak_during(|| key.sign(&msg));
    let (with_ctx, ctx) = peak_during(|| key.try_sign_with_context(&msg, b"context", None).unwrap());
    let (split, multi) = peak_during(|| key.multipart_sign(&parts));
    println!("{name}: peak heap signing: empty {empty} B; 1 MiB: sign {sign} B, try_sign_with_context {ctx} B, multipart_sign {multi} B");
    assert!(
        sign <= empty + BOUND && ctx <= empty_ctx + BOUND && multi <= empty + BOUND,
        "{name}: signing a {MSG}-byte message used sign {sign} B, try_sign_with_context {ctx} B, multipart_sign {multi} B of heap; an empty message {empty} B (allowed growth {BOUND} B)"
    );
    assert!(split == whole, "{name}: multipart signature differs from the whole-message signature");
    let vk = key.as_ref();
    assert!(vk.verify(&msg, &whole).is_ok(), "{name}: signature does not verify");
    assert!(vk.try_verify_with_context(&msg, b"context", &with_ctx).is_ok(), "{name}: context signature does not verify");
    assert!(vk.verify(&msg[..MSG - 1], &whole).is_err(), "{name}: shortened message accepted");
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
