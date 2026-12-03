//! Key generation on the Metal backend must not free a heap block that still holds SK.seed or
//! SK.prf.
//!
//! This test binary's allocator searches every block as it is freed (and so every block moved by
//! a reallocation) for SK.seed and SK.prf. For all twelve sets, the typed keygen and
//! keygen_internal and the generic MetalSigner::keygen / shake_keygen write the key into the
//! caller's buffers; none may leave a copy in freed heap memory. Control: a heap copy of the
//! secret key, dropped unwiped, must be caught.

use slhdsa_metal::MetalSigner;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicUsize, Ordering};

const LEN: usize = 16;
const PATTERNS: usize = 2;
static WATCHING: AtomicBool = AtomicBool::new(false);
static FOUND: AtomicUsize = AtomicUsize::new(0);
#[allow(clippy::declare_interior_mutable_const)]
const ZERO: AtomicU8 = AtomicU8::new(0);
#[allow(clippy::declare_interior_mutable_const)]
const ROW: [AtomicU8; LEN] = [ZERO; LEN];
static WANTED: [[AtomicU8; LEN]; PATTERNS] = [ROW; PATTERNS];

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
            for pattern in &WANTED {
                let mut want = [0u8; LEN];
                for (w, p) in want.iter_mut().zip(pattern.iter()) {
                    *w = p.load(Ordering::Relaxed);
                }
                if block.windows(LEN).any(|w| w == want) {
                    FOUND.fetch_add(1, Ordering::Relaxed);
                }
            }
        }
        unsafe { System.dealloc(ptr, layout) }
    }
    // realloc is the default (allocate, copy, free through dealloc above).
}

#[global_allocator]
static ALLOCATOR: Watching = Watching;

/// Run f while the allocator watches for the patterns; how many (block, pattern) matches.
fn freed_with(patterns: [&[u8]; PATTERNS], f: impl FnOnce()) -> usize {
    for (slot, pattern) in WANTED.iter().zip(patterns) {
        for (s, b) in slot.iter().zip(pattern) {
            s.store(*b, Ordering::Relaxed);
        }
    }
    FOUND.store(0, Ordering::Relaxed);
    WATCHING.store(true, Ordering::SeqCst);
    f();
    WATCHING.store(false, Ordering::SeqCst);
    FOUND.load(Ordering::Relaxed)
}

#[test]
fn keygen_frees_no_heap_copy_of_the_secret_key() {
    let gpu = MetalSigner::new().expect("failed to initialize Metal GPU signer");
    macro_rules! check {
        ($set:ident, $keygen:ident) => {{
            use slhdsa_metal::$set as m;
            use m::params::{N, PARAMS, PK_BYTES, SEED_BYTES, SK_BYTES};
            let seeds: [u8; SEED_BYTES] = core::array::from_fn(|i| (i as u8).wrapping_mul(0x9d).wrapping_add(0x3b + N as u8));
            let sk_seed: [u8; N] = seeds[..N].try_into().unwrap();
            let sk_prf: [u8; N] = seeds[N..2 * N].try_into().unwrap();
            let pk_seed: [u8; N] = seeds[2 * N..].try_into().unwrap();
            let mut sk = [0u8; SK_BYTES];
            let mut pk = [0u8; PK_BYTES];
            let mut sk2 = [0u8; SK_BYTES];
            let mut pk2 = [0u8; PK_BYTES];
            let mut kept = ([0u8; SK_BYTES], [0u8; PK_BYTES]);
            let found = freed_with([&sk_seed[..LEN], &sk_prf[..LEN]], || {
                m::keygen(&gpu, &seeds, &mut sk, &mut pk).unwrap();
                kept = m::keygen_internal(&gpu, &sk_seed, &sk_prf, &pk_seed).unwrap();
                gpu.$keygen::<N>(&PARAMS, &seeds, &mut sk2, &mut pk2).unwrap();
            });
            assert_eq!(found, 0, "{}: key generation freed {} heap block(s) holding SK.seed or SK.prf", stringify!($set), found);
            assert_eq!(kept.0, sk);
            assert_eq!(sk2, sk);
            // Control: the search finds the seeds in a heap copy of the key dropped unwiped.
            let control = freed_with([&sk_seed[..LEN], &sk_prf[..LEN]], || drop(std::hint::black_box(sk.to_vec())));
            assert!(control > 0, "{}: control not detected", stringify!($set));
        }};
    }
    check!(sha2_128s, keygen);
    check!(sha2_128f, keygen);
    check!(sha2_192s, keygen);
    check!(sha2_192f, keygen);
    check!(sha2_256s, keygen);
    check!(sha2_256f, keygen);
    check!(shake_128s, shake_keygen);
    check!(shake_128f, shake_keygen);
    check!(shake_192s, shake_keygen);
    check!(shake_192f, shake_keygen);
    check!(shake_256s, shake_keygen);
    check!(shake_256f, shake_keygen);
}
