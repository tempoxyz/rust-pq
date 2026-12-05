//! A private key or signature of the wrong length is refused before the decoder
//! writes a key- or signature-sized buffer or overwrites the stack: measured as the
//! bytes of a stack this test owns that the refused decode wrote.
#![cfg(all(unix, feature = "alloc"))]

use pkcs8::der::asn1::OctetStringRef;
use pkcs8::der::Encode;
use pkcs8::spki::AlgorithmIdentifierRef;
use pkcs8::{DecodePrivateKey, EncodePrivateKey, PrivateKeyInfoRef};
use slh_dsa::{Signature, SigningKey};
use std::ffi::c_void;

extern "C" {
    fn pthread_attr_setstack(attr: *mut libc::pthread_attr_t, addr: *mut c_void, size: usize) -> libc::c_int;
}

const STACK_BYTES: usize = 1 << 20;
const FILL: u8 = 0x5A;

/// Bytes of a stack this test owns that differ from the fill after f ran on it.
fn stack_bytes_written(f: Box<dyn FnOnce() + Send>) -> usize {
    extern "C" fn start(arg: *mut c_void) -> *mut c_void {
        // SAFETY: arg is the box leaked below, passed to exactly one thread.
        let f: Box<Box<dyn FnOnce() + Send>> = unsafe { Box::from_raw(arg.cast()) };
        if std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f())).is_err() {
            std::process::abort();
        }
        std::ptr::null_mut()
    }
    // SAFETY: plain mmap and pthreads; the mapping outlives the joined thread.
    unsafe {
        let stack = libc::mmap(std::ptr::null_mut(), STACK_BYTES, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANON, -1, 0);
        assert!(stack != libc::MAP_FAILED);
        std::ptr::write_bytes(stack.cast::<u8>(), FILL, STACK_BYTES);
        let mut attr: libc::pthread_attr_t = std::mem::zeroed();
        assert_eq!(libc::pthread_attr_init(&mut attr), 0);
        assert_eq!(pthread_attr_setstack(&mut attr, stack, STACK_BYTES), 0);
        let mut thread: libc::pthread_t = std::mem::zeroed();
        assert_eq!(libc::pthread_create(&mut thread, &attr, start, Box::into_raw(Box::new(f)).cast()), 0);
        assert_eq!(libc::pthread_join(thread, std::ptr::null_mut()), 0);
        libc::pthread_attr_destroy(&mut attr);
        let n = std::slice::from_raw_parts(stack.cast::<u8>(), STACK_BYTES).iter().filter(|b| **b != FILL).count();
        libc::munmap(stack, STACK_BYTES);
        n
    }
}

/// Stack written by a refused decode, beyond what an empty run writes.
const REFUSAL_BUDGET: usize = 4096;

macro_rules! set_tests {
    ($($name:ident: $p:ty;)*) => {$(
        mod $name {
            use super::*;
            type P = $p;

            fn key() -> SigningKey<P> {
                let name = <P as slh_dsa::ParameterSet>::NAME;
                let n = if name.contains("128") { 16 } else if name.contains("192") { 24 } else { 32 };
                let seed = |b: u8| -> Vec<u8> { (0..n as u8).map(|i| i.wrapping_mul(b).wrapping_add(3)).collect() };
                SigningKey::<P>::slh_keygen_internal(&seed(1), &seed(2), &seed(3))
            }

            #[test]
            fn wrong_lengths_are_refused_before_writing_buffers() {
                let sk = key();
                let raw = sk.to_vec();
                let sig_len = sk.try_sign_with_context(b"m", b"", None).unwrap().to_vec().len();
                let baseline = stack_bytes_written(Box::new(|| {}));
                let mut lengths = vec![0, 1];
                let mut cases: Vec<(String, Box<dyn FnOnce() + Send>)> = Vec::new();
                for len in [0, 1, raw.len() - 1, raw.len() + 1] {
                    let bytes: Vec<u8> = raw.iter().copied().cycle().take(len).collect();
                    let b = bytes.clone();
                    cases.push((format!("SigningKey::try_from, {len} bytes"), Box::new(move || assert!(SigningKey::<P>::try_from(&b[..]).is_err()))));
                    let alg = AlgorithmIdentifierRef { oid: PrivateKeyInfoRef::try_from(sk.to_pkcs8_der().unwrap().as_bytes()).unwrap().algorithm.oid, parameters: None };
                    let der = PrivateKeyInfoRef::new(alg, OctetStringRef::new(&bytes).unwrap()).to_der().unwrap();
                    cases.push((format!("SigningKey::from_pkcs8_der, {len}-byte key"), Box::new(move || assert!(SigningKey::<P>::from_pkcs8_der(&der).is_err()))));
                }
                lengths.extend([sig_len - 1, sig_len + 1]);
                for len in lengths {
                    let bytes = vec![7u8; len];
                    cases.push((format!("Signature::try_from, {len} bytes"), Box::new(move || assert!(Signature::<P>::try_from(&bytes[..]).is_err()))));
                }
                let mut over = Vec::new();
                for (what, f) in cases {
                    let n = stack_bytes_written(f).saturating_sub(baseline);
                    if n > REFUSAL_BUDGET {
                        over.push(format!("{what}: {n} bytes"));
                    }
                }
                // Controls: accepted decodes write the key-sized scrub and the signature.
                let good = raw.clone();
                let n = stack_bytes_written(Box::new(move || {
                    let key = SigningKey::<P>::try_from(std::hint::black_box(&good[..])).expect("valid key");
                    std::hint::black_box(key);
                })).saturating_sub(baseline);
                assert!(n > 32 * 1024, "control: accepted key decode wrote only {n} bytes of stack");
                let sig = sk.try_sign_with_context(b"m", b"", None).unwrap().to_vec();
                let n = stack_bytes_written(Box::new(move || {
                    let sig = Signature::<P>::try_from(std::hint::black_box(&sig[..])).expect("valid signature");
                    std::hint::black_box(sig);
                })).saturating_sub(baseline);
                assert!(n >= sig_len / 2, "control: accepted signature decode wrote only {n} bytes of stack");
                assert!(over.is_empty(), "refused decodes wrote more than {REFUSAL_BUDGET} bytes of stack: {over:?}");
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
