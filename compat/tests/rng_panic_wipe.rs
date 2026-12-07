//! Is the hedged-signing randomizer wiped from the stack when
//! `try_sign_with_rng`'s random source fails after writing into the buffer, or
//! panics after writing into it? (When the source succeeds, signing itself takes
//! copies of the randomizer, which this test does not cover.)
//!
//! Each scenario runs on a thread whose stack is memory this test owns, so the
//! whole stack can be searched afterwards for the bytes the
//! random source wrote. The source writes a fixed pattern one byte at a time,
//! computing each byte as it goes, so the only copy is the one in the buffer it
//! was given. A control writes the pattern on purpose and must find it, otherwise
//! the search proves nothing.
#![cfg(unix)]
#![allow(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap,
    reason = "test and benchmark code: a panic is a failure report, and every input is fixed"
)]

use slh_dsa::signature::rand_core::{TryCryptoRng, TryRng};
use slh_dsa::signature::RandomizedSigner;
use slh_dsa::{ParameterSet, SigningKey};
use std::ffi::c_void;

extern "C" {
    fn pthread_attr_setstack(attr: *mut libc::pthread_attr_t, addr: *mut c_void, size: usize) -> libc::c_int;
}

const STACK_BYTES: usize = 4 << 20;
const FILL: u8 = 0xA5;

type Scenario = Box<dyn FnOnce() + Send>;

/// Run `f` on a fresh thread whose stack is returned afterwards.
fn on_owned_stack(f: impl FnOnce() + Send + 'static) -> Vec<u8> {
    extern "C" fn start(arg: *mut c_void) -> *mut c_void {
        // SAFETY: `arg` is the box leaked below, passed to exactly one thread.
        let f: Scenario = *unsafe { Box::from_raw(arg.cast::<Scenario>()) };
        if std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| deep(f))).is_err() {
            std::process::abort();
        }
        std::ptr::null_mut()
    }
    // SAFETY: plain use of mmap and pthreads. The mapping outlives the thread
    // (it is joined before the memory is read) and is unmapped at the end.
    unsafe {
        let stack = libc::mmap(
            std::ptr::null_mut(),
            STACK_BYTES,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANON,
            -1,
            0,
        );
        assert!(stack != libc::MAP_FAILED);
        std::ptr::write_bytes(stack.cast::<u8>(), FILL, STACK_BYTES);
        let mut attr: libc::pthread_attr_t = std::mem::zeroed();
        assert_eq!(libc::pthread_attr_init(&raw mut attr), 0);
        assert_eq!(pthread_attr_setstack(&raw mut attr, stack, STACK_BYTES), 0);
        let arg: Box<Scenario> = Box::new(Box::new(f));
        let mut thread: libc::pthread_t = std::mem::zeroed();
        assert_eq!(libc::pthread_create(&raw mut thread, &raw const attr, start, Box::into_raw(arg).cast()), 0);
        assert_eq!(libc::pthread_join(thread, std::ptr::null_mut()), 0);
        libc::pthread_attr_destroy(&raw mut attr);
        let copy = std::slice::from_raw_parts(stack.cast::<u8>(), STACK_BYTES).to_vec();
        libc::munmap(stack, STACK_BYTES);
        copy
    }
}

/// Run `f` 64 KiB below the top of the stack, out of reach of what the thread's
/// exit writes there afterwards.
#[inline(never)]
#[allow(clippy::large_stack_arrays, reason = "the padding is meant to be on the stack")]
fn deep(f: Scenario) {
    let mut pad = [0u8; 64 * 1024];
    std::hint::black_box(&mut pad);
    f();
    std::hint::black_box(&mut pad);
}

/// Byte `i` of the pattern the random sources write.
fn pattern_byte(i: usize) -> u8 {
    (i as u8).wrapping_mul(0x5d).wrapping_add(0x29) ^ 0x80
}

fn pattern(n: usize) -> Vec<u8> {
    (0..n).map(pattern_byte).collect()
}

/// Where `pattern` occurs in `stack`.
fn occurrences(stack: &[u8], pattern: &[u8]) -> Vec<usize> {
    stack.windows(pattern.len()).enumerate().filter(|(_, w)| *w == pattern).map(|(i, _)| i).collect()
}

/// How the random source ends after writing the pattern.
#[derive(Clone, Copy, Debug, PartialEq)]
enum End {
    Err,
    Panic,
}

struct PatternRng(End);

#[derive(Debug)]
struct Failed;

impl core::fmt::Display for Failed {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("no randomness")
    }
}

impl core::error::Error for Failed {}

impl TryRng for PatternRng {
    type Error = Failed;

    fn try_next_u32(&mut self) -> Result<u32, Failed> {
        panic!("hedged signing only fills byte buffers")
    }

    fn try_next_u64(&mut self) -> Result<u64, Failed> {
        panic!("hedged signing only fills byte buffers")
    }

    #[inline(never)]
    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Failed> {
        for (i, b) in dst.iter_mut().enumerate() {
            *b = std::hint::black_box(pattern_byte(i));
        }
        std::hint::black_box(&dst);
        match self.0 {
            End::Err => Err(Failed),
            End::Panic => panic!("random source failed (on purpose, in a test)"),
        }
    }
}

impl TryCryptoRng for PatternRng {}

/// Sign with `PatternRng(end)` on an owned stack and return the stack.
fn scenario<P: ParameterSet + 'static>(sk: &[u8], end: End) -> Vec<u8> {
    let sk = sk.to_vec();
    on_owned_stack(move || {
        let key = SigningKey::<P>::try_from(&sk[..]).unwrap();
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            key.try_sign_with_rng(&mut PatternRng(end), b"a message to sign")
        }));
        match (end, r) {
            (End::Err, Ok(Err(_))) | (End::Panic, Err(_)) => {}
            (end, r) => panic!("{end:?}: unexpected outcome (signed: {})", matches!(r, Ok(Ok(_)))),
        }
        std::hint::black_box(&key);
    })
}

/// Write `v` into a local array and return without wiping it.
#[inline(never)]
fn plant(v: &[u8]) {
    let mut frame = [0u8; 1024];
    frame[512..512 + v.len()].copy_from_slice(v);
    std::hint::black_box(&mut frame);
}

fn check<P: ParameterSet + 'static>(name: &str, n: usize, sk: &[u8]) {
    let pat = pattern(n);

    // Control: the search finds the pattern where it is written on purpose.
    let p2 = pat.clone();
    let stack = on_owned_stack(move || plant(&p2));
    assert!(!occurrences(&stack, &pat).is_empty(), "{name}: control: the planted pattern was not found");

    let mut left = Vec::new();
    for end in [End::Err, End::Panic] {
        let stack = scenario::<P>(sk, end);
        let whole = occurrences(&stack, &pat);
        let half = occurrences(&stack, &pat[..n / 2]);
        println!("{name}: random source ends {end:?}: randomizer found {} times whole, {} times as its first half", whole.len(), half.len());
        if !whole.is_empty() || !half.is_empty() {
            left.push(format!("{end:?} (at {:?} below the top)", whole.iter().chain(half.iter()).map(|i| STACK_BYTES - i).collect::<Vec<_>>()));
        }
    }
    assert!(left.is_empty(), "{name}: the randomizer is left on the stack when the random source ends {}", left.join(", "));
}

#[test]
fn sha2_128f() {
    let mut sk = [0u8; 64];
    let mut pk = [0u8; 32];
    slhdsa::sha2_128f::keygen(&[0x11; 48], &mut sk, &mut pk);
    check::<slh_dsa::Sha2_128f>("sha2_128f", 16, &sk);
}

#[test]
fn sha2_256f() {
    let mut sk = [0u8; 128];
    let mut pk = [0u8; 64];
    slhdsa::sha2_256f::keygen(&[0x22; 96], &mut sk, &mut pk);
    check::<slh_dsa::Sha2_256f>("sha2_256f", 32, &sk);
}

#[test]
fn shake_128f() {
    let mut sk = [0u8; 64];
    let mut pk = [0u8; 32];
    slhdsa::shake_128f::keygen(&[0x33; 48], &mut sk, &mut pk);
    check::<slh_dsa::Shake128f>("shake_128f", 16, &sk);
}
