//! A malformed signature length or a context longer than 255 bytes is refused before the
//! message is read, so refusing it costs the same however long the message is: every pure
//! verify entry point of every set gets a message no byte of which may be read.
#![cfg(any(target_os = "linux", target_os = "macos"))]

// The message lies in memory mapped with no access: reading any byte of it faults, and the
// handler below ends the test binary with a message. Mapping costs no memory, so the message
// can be far longer than the machine's RAM.
extern "C" {
    fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    fn signal(sig: i32, handler: usize) -> usize;
    fn write(fd: i32, buf: *const u8, n: usize) -> isize;
    fn _exit(code: i32) -> !;
}
#[cfg(target_os = "linux")]
const MAP_FLAGS: i32 = 0x02 | 0x20 | 0x4000; // MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE
#[cfg(target_os = "macos")]
const MAP_FLAGS: i32 = 0x02 | 0x1000 | 0x40; // MAP_PRIVATE | MAP_ANON | MAP_NORESERVE
#[cfg(target_os = "linux")]
const FAULTS: [i32; 2] = [11, 7]; // SIGSEGV, SIGBUS
#[cfg(target_os = "macos")]
const FAULTS: [i32; 2] = [11, 10];

extern "C" fn on_fault(_: i32) {
    let msg = b"\nFAIL: the verifier read the message before refusing a malformed input\n";
    unsafe {
        write(2, msg.as_ptr(), msg.len());
        _exit(1)
    }
}

fn untouchable(len: usize) -> &'static [u8] {
    for s in FAULTS {
        unsafe { signal(s, on_fault as usize) };
    }
    let p = unsafe { mmap(core::ptr::null_mut(), len, 0, MAP_FLAGS, -1, 0) };
    assert_ne!(p as isize, -1, "mmap");
    // SAFETY: the mapping is never unmapped; the bytes may not be read, which is the point.
    unsafe { core::slice::from_raw_parts(p, len) }
}

/// Lengths of the message: short, past the 1024-byte streaming threshold, and 1 GiB.
const LENS: [usize; 3] = [100, 1500, 1 << 30];

macro_rules! sets {
    ($($set:ident),*) => {$({
        use slhdsa::$set as s;
        let (n, sig_bytes) = (s::params::N, s::params::SIG_BYTES);
        let pk = [7u8; s::params::PK_BYTES];
        let buf = vec![0x5au8; sig_bytes + 1];
        let long_ctx = [1u8; 300];
        for len in LENS {
            let m = untouchable(len);
            for sl in [0, 1, n - 1, n, sig_bytes - 1, sig_bytes + 1] {
                let sig = &buf[..sl];
                for ctx in [&b""[..], b"ctx"] {
                    assert!(!s::verify(m, sig, ctx, &pk), "{}: verify accepted", stringify!($set));
                    assert!(!s::slh_verify(m, sig, ctx, &pk), "{}: slh_verify accepted", stringify!($set));
                }
                assert!(!s::slh_verify_internal(m, sig, &pk), "{}: slh_verify_internal accepted", stringify!($set));
            }
            for cl in [256, 300] {
                let sig = &buf[..sig_bytes];
                assert!(!s::verify(m, sig, &long_ctx[..cl], &pk));
                assert!(!s::slh_verify(m, sig, &long_ctx[..cl], &pk));
            }
        }
    })*};
}

#[test]
fn malformed_inputs_are_refused_without_reading_the_message() {
    sets!(sha2_128s, sha2_128f, sha2_192s, sha2_192f, sha2_256s, sha2_256f,
          shake_128s, shake_128f, shake_192s, shake_192f, shake_256s, shake_256f);
}
