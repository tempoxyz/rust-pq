//! MGF1 (RFC 8017 B.2.1) output-length bound, for every MGF1 in the crate.
//!
//! A mask longer than 2^32 * hLen must be rejected before any hashing:
//! otherwise the 32-bit counter either overflows (panicking for the largest
//! valid lengths when overflow checks are on) or wraps and repeats the mask.
//! Each call runs on its own thread with a deadline, so an implementation that
//! starts hashing instead of rejecting fails here within seconds; this file is
//! its own test binary, so such a runaway thread dies when the binary exits.

use std::panic;
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

type Mgf1 = fn(&[u8], usize) -> Vec<u8>;

const MGF1S: [(&str, Mgf1, u64); 2] = [
    ("MGF1-SHA-256", slhdsa::hash::mgf1_sha256, 32),
    ("MGF1-SHA-512", slhdsa::hash::mgf1_sha512, 64),
];

/// Runs f(seed, len) on a thread; returns its panic message, or None if it
/// returned normally or was still running after the deadline.
fn rejection(f: Mgf1, len: usize) -> Option<String> {
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        let r = panic::catch_unwind(|| f(&[0x5a; 80], len).len());
        let _ = tx.send(r.err().map(|e| {
            e.downcast_ref::<&str>()
                .map(|s| s.to_string())
                .or_else(|| e.downcast_ref::<String>().cloned())
                .unwrap_or_default()
        }));
    });
    rx.recv_timeout(Duration::from_secs(3)).ok().flatten()
}

#[test]
#[cfg(target_pointer_width = "64")]
fn mgf1_rejects_masks_longer_than_2_pow_32_hlen_up_front() {
    let mut failures = Vec::new();
    for (name, f, hlen) in MGF1S {
        let max = hlen << 32;
        for len in [max + 1, max + hlen, 2 * max, usize::MAX as u64] {
            match rejection(f, len as usize) {
                Some(msg) if msg.contains("mask too long") => {}
                other => failures.push(format!("{name} len {len}: {other:?}")),
            }
        }
    }
    assert!(failures.is_empty(), "not rejected up front: {failures:#?}");
}

#[test]
fn mgf1_short_masks_unchanged() {
    // Every FIPS 205 SHA-2 set calls MGF1 with m <= 49. Shorter masks are
    // prefixes of longer ones, and the first hLen bytes are SHA(seed || 0).
    for (name, f, hlen) in MGF1S {
        let long = f(b"seed", 3 * hlen as usize + 5);
        for len in [0, 1, 30, 49, hlen as usize, hlen as usize + 1] {
            assert_eq!(f(b"seed", len), long[..len], "{name} len {len}");
        }
    }
    assert_eq!(slhdsa::hash::mgf1_sha256(b"seed", 32), slhdsa::sha256::sha256(b"seed\0\0\0\0").to_vec());
    assert_eq!(slhdsa::hash::mgf1_sha512(b"seed", 64), slhdsa::sha512::sha512(b"seed\0\0\0\0").to_vec());
}
