//! SHAKE signing on the Metal backend must not free a heap block that still holds SK.prf.
//!
//! This test binary's allocator searches every block as it is freed (and so every block moved by
//! a reallocation) for SK.prf. Each SHAKE set signs through every signing entry point of its
//! typed module; none may free a block containing SK.prf. Control: a heap copy of the secret
//! key, dropped unwiped, must be caught.

use slhdsa_metal::MetalSigner;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicUsize, Ordering};

const LEN: usize = 16;
static WATCHING: AtomicBool = AtomicBool::new(false);
static FOUND: AtomicUsize = AtomicUsize::new(0);
#[allow(clippy::declare_interior_mutable_const)]
const ZERO: AtomicU8 = AtomicU8::new(0);
static WANTED: [AtomicU8; LEN] = [ZERO; LEN];

struct Watching;

// SAFETY: every call is passed on to the system allocator unchanged; the block being freed is
// only read, while it is still allocated.
unsafe impl GlobalAlloc for Watching {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        if WATCHING.load(Ordering::Relaxed) && layout.size() >= LEN {
            let block = unsafe { std::slice::from_raw_parts(ptr, layout.size()) };
            let mut want = [0u8; LEN];
            for (w, p) in want.iter_mut().zip(WANTED.iter()) {
                *w = p.load(Ordering::Relaxed);
            }
            if block.windows(LEN).any(|w| w == want) {
                FOUND.fetch_add(1, Ordering::Relaxed);
            }
        }
        unsafe { System.dealloc(ptr, layout) }
    }
    // realloc is the default (allocate, copy, free through dealloc above).
}

#[global_allocator]
static ALLOCATOR: Watching = Watching;

/// Run f while the allocator watches for pattern; how many freed blocks held it.
fn freed_with(pattern: &[u8], f: impl FnOnce()) -> usize {
    for (slot, b) in WANTED.iter().zip(pattern) {
        slot.store(*b, Ordering::Relaxed);
    }
    FOUND.store(0, Ordering::Relaxed);
    WATCHING.store(true, Ordering::SeqCst);
    f();
    WATCHING.store(false, Ordering::SeqCst);
    FOUND.load(Ordering::Relaxed)
}

#[test]
fn shake_signing_frees_no_heap_copy_of_sk_prf() {
    let gpu = MetalSigner::new().expect("failed to initialize Metal GPU signer");
    macro_rules! check {
        ($set:ident) => {{
            use slhdsa_metal::$set as m;
            use m::params::{N, PK_BYTES, SEED_BYTES, SK_BYTES};
            let seeds: [u8; SEED_BYTES] = core::array::from_fn(|i| (i as u8).wrapping_mul(0x9d).wrapping_add(0x3b + N as u8));
            let mut sk = [0u8; SK_BYTES];
            let mut pk = [0u8; PK_BYTES];
            slhdsa::$set::keygen(&seeds, &mut sk, &mut pk);
            let sk_prf = &seeds[N..N + LEN];
            let addrnd = [0x42u8; N];
            let found = freed_with(sk_prf, || {
                m::sign(&gpu, b"message", b"ctx", &sk, &addrnd).unwrap().unwrap();
                m::sign_deterministic(&gpu, b"message", b"ctx", &sk).unwrap().unwrap();
                m::sign_internal(&gpu, b"message", &sk, &addrnd).unwrap();
                m::sign_batch_same_key(&gpu, &sk, &[b"first", b"second"], b"", &[&addrnd, &addrnd]).unwrap().unwrap();
                m::sign_deterministic_batch_same_key(&gpu, &sk, &[b"first"], b"").unwrap().unwrap();
            });
            assert_eq!(found, 0, "{}: SHAKE signing freed {} heap block(s) holding SK.prf", stringify!($set), found);
            // Control: the search finds SK.prf in a heap copy of the key dropped unwiped.
            let control = freed_with(sk_prf, || drop(std::hint::black_box(sk.to_vec())));
            assert!(control > 0, "{}: control not detected", stringify!($set));
        }};
    }
    check!(shake_128s);
    check!(shake_128f);
    check!(shake_192s);
    check!(shake_192f);
    check!(shake_256s);
    check!(shake_256f);
}
