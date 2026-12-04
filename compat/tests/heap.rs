//! A signing key's secret is wiped before its memory is freed.
//!
//! `SigningKey` keeps its secret in a heap allocation of its own, `SK_BYTES` long, and
//! implements `ZeroizeOnDrop` (checked at compile time for every parameter set). This test
//! binary's allocator passes every call on to the system allocator. While a test builds keys
//! (`slh_keygen_internal`, `clone`, `try_from` bytes) it records the allocations of exactly
//! `SK_BYTES`; those still live once the keys are built are the keys' own, and when one of them
//! is freed the allocator checks that all of its bytes are zero. A control checks that a block
//! of that size freed without wiping is seen as such.

use hybrid_array::typenum::Unsigned;
use slh_dsa::{ParameterSet, SigningKey, SigningKeyLen};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicU8, AtomicUsize, Ordering};
use std::sync::Mutex;
use zeroize::{ZeroizeOnDrop, Zeroizing};

/// Compiles only for a type that wipes itself when dropped.
const fn assert_zeroize_on_drop<T: ZeroizeOnDrop>() {}

const SLOTS: usize = 32;
const FREE: u8 = 0;
/// Allocated while recording; not checked if freed before the recording ends.
const RECORDED: u8 = 1;
/// Still live when the recording ended: checked when freed.
const WATCHED: u8 = 2;

#[allow(clippy::declare_interior_mutable_const)]
const NO_PTR: AtomicUsize = AtomicUsize::new(0);
#[allow(clippy::declare_interior_mutable_const)]
const NO_STATE: AtomicU8 = AtomicU8::new(FREE);
static PTR: [AtomicUsize; SLOTS] = [NO_PTR; SLOTS];
static STATE: [AtomicU8; SLOTS] = [NO_STATE; SLOTS];
/// The size of the allocations recorded.
static SIZE: AtomicUsize = AtomicUsize::new(0);
static WIPED: AtomicUsize = AtomicUsize::new(0);
static NOT_WIPED: AtomicUsize = AtomicUsize::new(0);
/// One test at a time: the records are shared by the whole binary.
static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());

thread_local! {
    /// Set on the test's own thread while it builds what is recorded.
    static RECORDING: Cell<bool> = const { Cell::new(false) };
}

struct Proxy;

// SAFETY: every call is passed on to the system allocator unchanged. A watched block is only
// read, while it is still allocated.
unsafe impl GlobalAlloc for Proxy {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null()
            && layout.size() == SIZE.load(Ordering::Relaxed)
            && RECORDING.try_with(Cell::get).unwrap_or(false)
        {
            let slot = STATE.iter().position(|s| s.load(Ordering::Relaxed) == FREE).expect("too many records");
            PTR[slot].store(ptr as usize, Ordering::Relaxed);
            STATE[slot].store(RECORDED, Ordering::Release);
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        for (p, s) in PTR.iter().zip(&STATE) {
            let state = s.load(Ordering::Acquire);
            if state != FREE && p.load(Ordering::Relaxed) == ptr as usize {
                if state == WATCHED {
                    let block = unsafe { std::slice::from_raw_parts(ptr, layout.size()) };
                    let counter = if block.iter().all(|b| *b == 0) { &WIPED } else { &NOT_WIPED };
                    counter.fetch_add(1, Ordering::Relaxed);
                }
                s.store(FREE, Ordering::Release);
            }
        }
        unsafe { System.dealloc(ptr, layout) }
    }
    // `realloc` is the default: allocate, copy, and free the old block through `dealloc`.
}

#[global_allocator]
static ALLOCATOR: Proxy = Proxy;

/// Run `f`, recording its allocations of `size` bytes, and watch those still live when it
/// returns; with how many are watched.
fn watch_allocations<T>(size: usize, f: impl FnOnce() -> T) -> (T, usize) {
    WIPED.store(0, Ordering::Relaxed);
    NOT_WIPED.store(0, Ordering::Relaxed);
    SIZE.store(size, Ordering::Relaxed);
    RECORDING.set(true);
    let out = f();
    RECORDING.set(false);
    SIZE.store(0, Ordering::Relaxed);
    let mut watched = 0;
    for s in &STATE {
        if s.compare_exchange(RECORDED, WATCHED, Ordering::AcqRel, Ordering::Relaxed).is_ok() {
            watched += 1;
        }
    }
    (out, watched)
}

/// (wiped, not wiped) among the watched blocks freed so far.
fn freed() -> (usize, usize) {
    (WIPED.load(Ordering::Relaxed), NOT_WIPED.load(Ordering::Relaxed))
}

/// Stamps one `#[test]` per parameter set, in a module named after the check, that calls the
/// check for that set's type.
macro_rules! test_parameter_sets {
    ($check:ident) => {
        mod $check {
            #[test]
            fn sha2_128s() {
                super::$check::<slh_dsa::Sha2_128s>()
            }
            #[test]
            fn sha2_128f() {
                super::$check::<slh_dsa::Sha2_128f>()
            }
            #[test]
            fn sha2_192s() {
                super::$check::<slh_dsa::Sha2_192s>()
            }
            #[test]
            fn sha2_192f() {
                super::$check::<slh_dsa::Sha2_192f>()
            }
            #[test]
            fn sha2_256s() {
                super::$check::<slh_dsa::Sha2_256s>()
            }
            #[test]
            fn sha2_256f() {
                super::$check::<slh_dsa::Sha2_256f>()
            }
            #[test]
            fn shake_128s() {
                super::$check::<slh_dsa::Shake128s>()
            }
            #[test]
            fn shake_128f() {
                super::$check::<slh_dsa::Shake128f>()
            }
            #[test]
            fn shake_192s() {
                super::$check::<slh_dsa::Shake192s>()
            }
            #[test]
            fn shake_192f() {
                super::$check::<slh_dsa::Shake192f>()
            }
            #[test]
            fn shake_256s() {
                super::$check::<slh_dsa::Shake256s>()
            }
            #[test]
            fn shake_256f() {
                super::$check::<slh_dsa::Shake256f>()
            }
        }
    };
}

fn signing_key_wiped_on_drop<P: ParameterSet>() {
    const { assert_zeroize_on_drop::<SigningKey<P>>() };
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    let sk_bytes = <P as SigningKeyLen>::SkLen::USIZE;
    let n = sk_bytes / 4;
    let seeds: Vec<u8> = (0..3 * n).map(|i| (i as u8).wrapping_mul(0x65).wrapping_add(0x11)).collect();
    let encoded = SigningKey::<P>::slh_keygen_internal(&seeds[..n], &seeds[n..2 * n], &seeds[2 * n..]).to_bytes();

    let (keys, watched) = watch_allocations(sk_bytes, || {
        let generated = SigningKey::<P>::slh_keygen_internal(&seeds[..n], &seeds[n..2 * n], &seeds[2 * n..]);
        let cloned = generated.clone();
        let parsed = SigningKey::<P>::try_from(&encoded[..]).unwrap();
        (generated, cloned, parsed)
    });
    assert_eq!(watched, 3, "one allocation of {sk_bytes} bytes per key");
    assert!(keys.0 == keys.1 && keys.1 == keys.2);
    assert_eq!(keys.0.to_bytes(), encoded);
    drop(keys);
    assert_eq!(freed(), (3, 0));
}
test_parameter_sets!(signing_key_wiped_on_drop);

#[test]
fn control_block_freed_without_wiping_is_seen() {
    let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
    for size in [64, 96, 128] {
        let (block, watched) = watch_allocations(size, || vec![0xa5u8; size]);
        assert_eq!(watched, 1);
        drop(std::hint::black_box(block));
        assert_eq!(freed(), (0, 1));

        let (block, watched) = watch_allocations(size, || Zeroizing::new(vec![0xa5u8; size]));
        assert_eq!(watched, 1);
        drop(std::hint::black_box(block));
        assert_eq!(freed(), (1, 0));
    }
}
