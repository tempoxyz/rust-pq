//! Wrong-length key and signature decodes are rejected with the exact error
//! variant before allocating heap storage (all platforms, including
//! `--no-default-features`) or writing a key-scrub / signature-sized stack
//! buffer (measured on a dedicated stack on Unix without `catch_unwind`).

use pkcs8::der::asn1::{BitStringRef, OctetStringRef};
use pkcs8::der::Encode;
use pkcs8::spki::{self, AlgorithmIdentifierRef};
use pkcs8::{DecodePrivateKey, DecodePublicKey, KeyError, PrivateKeyInfoRef, SubjectPublicKeyInfoRef};
use slh_dsa::{ParameterSet, Signature, SigningKey, VerifyingKey};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

// Per-thread `const` TLS counters avoid cross-thread interference from other
// test threads or the test harness and never allocate or register destructors.
thread_local! {
    static COUNTING: Cell<bool> = const { Cell::new(false) };
    static ALLOC_COUNT: Cell<usize> = const { Cell::new(0) };
}

struct CountingAlloc;

// SAFETY: delegates every operation directly to the system allocator.
unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = COUNTING.try_with(|c| {
            if c.get() {
                let _ = ALLOC_COUNT.try_with(|n| n.set(n.get() + 1));
            }
        });
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: CountingAlloc = CountingAlloc;

/// Runs `f` while counting heap allocations made on the current thread.
fn count_allocs<R>(f: impl FnOnce() -> R) -> (R, usize) {
    ALLOC_COUNT.with(|n| n.set(0));
    COUNTING.with(|c| c.set(true));
    let res = f();
    COUNTING.with(|c| c.set(false));
    let n = ALLOC_COUNT.with(Cell::get);
    (res, n)
}

#[cfg(unix)]
mod unix_stack {
    use std::ffi::c_void;
    use std::sync::Mutex;

    static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());

    extern "C" {
        fn pthread_attr_setstack(
            attr: *mut libc::pthread_attr_t,
            addr: *mut c_void,
            size: usize,
        ) -> libc::c_int;
    }

    const STACK_BYTES: usize = 1 << 20;
    const FILL: u8 = 0x5A;
    pub const REFUSAL_BUDGET: usize = 4096;

    struct Job {
        work: Box<dyn FnOnce() -> bool + Send>,
        ok: bool,
    }

    /// Runs a non-panicking probe on a freshly filled 1 MiB stack and returns
    /// `(probe_succeeded, bytes_written)`.
    pub fn measure(f: Box<dyn FnOnce() -> bool + Send>) -> (bool, usize) {
        extern "C" fn start(arg: *mut c_void) -> *mut c_void {
            // SAFETY: `arg` points to a `Job` allocated on the caller's stack,
            // alive until `pthread_join` returns below.
            let job = unsafe { &mut *arg.cast::<Job>() };
            let work = std::mem::replace(&mut job.work, Box::new(|| true));
            job.ok = work();
            std::ptr::null_mut()
        }

        let _guard = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
        let mut job = Job { work: f, ok: false };
        // SAFETY: plain mmap and pthreads; both mapping and `job` outlive the joined thread.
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
            assert_eq!(libc::pthread_attr_init(&mut attr), 0);
            assert_eq!(pthread_attr_setstack(&mut attr, stack, STACK_BYTES), 0);
            let mut thread: libc::pthread_t = std::mem::zeroed();
            assert_eq!(
                libc::pthread_create(&mut thread, &attr, start, (&mut job as *mut Job).cast()),
                0
            );
            assert_eq!(libc::pthread_join(thread, std::ptr::null_mut()), 0);
            libc::pthread_attr_destroy(&mut attr);
            let n = std::slice::from_raw_parts(stack.cast::<u8>(), STACK_BYTES)
                .iter()
                .filter(|b| **b != FILL)
                .count();
            libc::munmap(stack, STACK_BYTES);
            (job.ok, n)
        }
    }
}

fn is_pkcs8_key_malformed<T>(res: pkcs8::Result<T>) -> bool {
    matches!(res, Err(pkcs8::Error::KeyMalformed(KeyError::Invalid)))
}

fn is_spki_key_malformed<T>(res: spki::Result<T>) -> bool {
    matches!(res, Err(spki::Error::KeyMalformed))
}

macro_rules! set_tests {
    ($($name:ident: $p:ty;)*) => {$(
        mod $name {
            use super::*;
            type P = $p;

            fn key() -> SigningKey<P> {
                let name = <P as ParameterSet>::NAME;
                let n = if name.contains("128") { 16 } else if name.contains("192") { 24 } else { 32 };
                let seed = |b: u8| -> Vec<u8> { (0..n as u8).map(|i| i.wrapping_mul(b).wrapping_add(3)).collect() };
                SigningKey::<P>::slh_keygen_internal(&seed(1), &seed(2), &seed(3))
            }

            #[test]
            fn wrong_lengths_refused_with_exact_errors_and_zero_heap_alloc() {
                let sk = key();
                let vk: &VerifyingKey<P> = sk.as_ref();
                let sk_raw = sk.to_bytes();
                let vk_raw = vk.to_bytes();
                let sig_raw = sk.try_sign_with_context(b"m", b"", None).unwrap().to_bytes();
                let alg = AlgorithmIdentifierRef {
                    oid: <P as ParameterSet>::ALGORITHM_OID,
                    parameters: None,
                };

                // Positive control: accepted SigningKey decode allocates heap storage.
                let (accepted_sk, allocs) = count_allocs(|| {
                    SigningKey::<P>::try_from(std::hint::black_box(sk_raw.as_slice()))
                });
                assert!(accepted_sk.is_ok());
                assert!(allocs >= 1, "control: accepted SigningKey::try_from made {allocs} heap allocs");
                drop(accepted_sk);

                // Refused SigningKey raw and PKCS#8 DER decodes make zero heap allocations.
                for len in [0, 1, sk_raw.len() - 1, sk_raw.len() + 1, sk_raw.len() * 2] {
                    let bytes: Vec<u8> = sk_raw.as_slice().iter().copied().cycle().take(len).collect();
                    let der = PrivateKeyInfoRef::new(alg, OctetStringRef::new(&bytes).unwrap())
                        .to_der()
                        .unwrap();

                    let (res, allocs) = count_allocs(|| SigningKey::<P>::try_from(bytes.as_slice()));
                    assert!(res.is_err(), "SigningKey::try_from accepted {len} bytes");
                    assert_eq!(allocs, 0, "SigningKey::try_from({len}B) allocated {allocs} times");

                    let (res, allocs) = count_allocs(|| SigningKey::<P>::from_pkcs8_der(&der));
                    assert!(
                        is_pkcs8_key_malformed(res),
                        "SigningKey::from_pkcs8_der({len}B) did not return KeyMalformed(Invalid)"
                    );
                    assert_eq!(allocs, 0, "SigningKey::from_pkcs8_der({len}B) allocated {allocs} times");
                }

                // Refused VerifyingKey raw and SPKI DER decodes make zero heap allocations.
                for len in [0, 1, vk_raw.len() - 1, vk_raw.len() + 1, vk_raw.len() * 2] {
                    let bytes: Vec<u8> = vk_raw.as_slice().iter().copied().cycle().take(len).collect();
                    let spki = SubjectPublicKeyInfoRef {
                        algorithm: alg,
                        subject_public_key: BitStringRef::from_bytes(&bytes).unwrap(),
                    };
                    let der = spki.to_der().unwrap();

                    let (res, allocs) = count_allocs(|| VerifyingKey::<P>::try_from(bytes.as_slice()));
                    assert!(res.is_err(), "VerifyingKey::try_from accepted {len} bytes");
                    assert_eq!(allocs, 0, "VerifyingKey::try_from({len}B) allocated {allocs} times");

                    let (res, allocs) = count_allocs(|| VerifyingKey::<P>::from_public_key_der(&der));
                    assert!(
                        is_spki_key_malformed(res),
                        "VerifyingKey::from_public_key_der({len}B) did not return KeyMalformed"
                    );
                    assert_eq!(allocs, 0, "VerifyingKey::from_public_key_der({len}B) allocated {allocs} times");
                }

                // Refused Signature raw decodes make zero heap allocations.
                for len in [0, 1, sig_raw.len() - 1, sig_raw.len() + 1] {
                    let bytes = vec![7u8; len];
                    let (res, allocs) = count_allocs(|| Signature::<P>::try_from(bytes.as_slice()));
                    assert!(res.is_err(), "Signature::try_from accepted {len} bytes");
                    assert_eq!(allocs, 0, "Signature::try_from({len}B) allocated {allocs} times");
                }
            }

            #[cfg(unix)]
            #[test]
            fn wrong_lengths_are_refused_before_writing_buffers() {
                let sk = key();
                let raw = sk.to_bytes().as_slice().to_vec();
                let sig_bytes = sk.try_sign_with_context(b"m", b"", None).unwrap().to_bytes().as_slice().to_vec();
                let sig_len = sig_bytes.len();
                let alg = AlgorithmIdentifierRef {
                    oid: <P as ParameterSet>::ALGORITHM_OID,
                    parameters: None,
                };

                let (ok, baseline) = unix_stack::measure(Box::new(|| true));
                assert!(ok);

                let mut cases: Vec<(String, Box<dyn FnOnce() -> bool + Send>)> = Vec::new();
                for len in [0, 1, raw.len() - 1, raw.len() + 1] {
                    let bytes: Vec<u8> = raw.iter().copied().cycle().take(len).collect();
                    let b = bytes.clone();
                    cases.push((
                        format!("SigningKey::try_from, {len} bytes"),
                        Box::new(move || SigningKey::<P>::try_from(&b[..]).is_err()),
                    ));
                    let der = PrivateKeyInfoRef::new(alg, OctetStringRef::new(&bytes).unwrap()).to_der().unwrap();
                    cases.push((
                        format!("SigningKey::from_pkcs8_der, {len}-byte key"),
                        Box::new(move || is_pkcs8_key_malformed(SigningKey::<P>::from_pkcs8_der(&der))),
                    ));
                }
                for len in [0, 1, sig_len - 1, sig_len + 1] {
                    let bytes = vec![7u8; len];
                    cases.push((
                        format!("Signature::try_from, {len} bytes"),
                        Box::new(move || Signature::<P>::try_from(&bytes[..]).is_err()),
                    ));
                }

                let mut over = Vec::new();
                for (what, f) in cases {
                    let (rejected, written) = unix_stack::measure(f);
                    assert!(rejected, "{what}: expected exact rejection");
                    let n = written.saturating_sub(baseline);
                    if n > unix_stack::REFUSAL_BUDGET {
                        over.push(format!("{what}: {n} bytes"));
                    }
                }

                // Controls: accepted decodes write the key-sized scrub and the signature.
                let good = raw.clone();
                let (accepted, written) = unix_stack::measure(Box::new(move || {
                    match SigningKey::<P>::try_from(std::hint::black_box(&good[..])) {
                        Ok(key) => {
                            std::hint::black_box(key);
                            true
                        }
                        Err(_) => false,
                    }
                }));
                assert!(accepted, "control: valid key decode failed");
                let n = written.saturating_sub(baseline);
                assert!(n > 32 * 1024, "control: accepted key decode wrote only {n} bytes of stack");

                let (accepted, written) = unix_stack::measure(Box::new(move || {
                    match Signature::<P>::try_from(std::hint::black_box(&sig_bytes[..])) {
                        Ok(sig) => {
                            std::hint::black_box(sig);
                            true
                        }
                        Err(_) => false,
                    }
                }));
                assert!(accepted, "control: valid signature decode failed");
                let n = written.saturating_sub(baseline);
                assert!(n >= sig_len / 2, "control: accepted signature decode wrote only {n} bytes of stack");
                assert!(
                    over.is_empty(),
                    "refused decodes wrote more than {} bytes of stack: {over:?}",
                    unix_stack::REFUSAL_BUDGET
                );
            }
        }
    )*};
}

set_tests! {
    sha2_128s: slh_dsa::Sha2_128s;
    sha2_128f: slh_dsa::Sha2_128f;
    sha2_192s: slh_dsa::Sha2_192s;
    sha2_192f: slh_dsa::Sha2_192f;
    sha2_256s: slh_dsa::Sha2_256s;
    sha2_256f: slh_dsa::Sha2_256f;
    shake_128s: slh_dsa::Shake128s;
    shake_128f: slh_dsa::Shake128f;
    shake_192s: slh_dsa::Shake192s;
    shake_192f: slh_dsa::Shake192f;
    shake_256s: slh_dsa::Shake256s;
    shake_256f: slh_dsa::Shake256f;
}
