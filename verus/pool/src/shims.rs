//! Trusted shims for the parts of rust/src/pool.rs that Verus cannot express
//! (function pointers, closures, unwinding, std::sync::{Mutex, Condvar}).
//! Everything marked external_body here is TRUSTED, see ../README.md.
#![allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// Address of the dispatcher's closure (models '(f as *const F).cast::<()>()').
pub uninterp spec fn closure_addr<F>(f: &F) -> *const ();

/// Ghost lease on the dispatcher's closure '&F'. The field is private, so code
/// outside this module can only obtain a lease from 'lease_new'.
pub tracked struct Lease {
    ghost data: *const (),
}

impl Lease {
    pub closed spec fn data(&self) -> *const () {
        self.data
    }
}

/// TRUSTED: models 'claim' erasing the closure to 'data' (+ 'trampoline::<F>').
/// The lease stands for the borrow 'f: &'a F' held by the guard.
#[verifier::external_body]
pub fn lease_new<F: Fn() + Sync>(f: &F) -> (r: (*const (), Tracked<Lease>))
    ensures
        r.0 == closure_addr(f),
        r.1@.data() == r.0,
{
    ((f as *const F).cast::<()>(), Tracked::assume_new())
}

/// The borrow of 'f' may end only with its lease handed back.
pub fn lease_end<F: Fn() + Sync>(f: &F, Tracked(lease): Tracked<Lease>)
    requires
        lease.data() == closure_addr(f),
{
}

/// TRUSTED: 'catch_unwind(|| run_worker_job(job.call, job.data))', and on Err
/// the payload drop inside a nested 'catch_unwind'. Calling requires a lease on
/// the exact closure 'data' points to. Returns whether the call panicked.
#[verifier::external_body]
pub fn catch_unwind_run_worker_job(data: *const (), Tracked(lease): Tracked<&Lease>) -> (panicked: bool)
    requires
        lease.data() == data,
{
    false
}

/// TRUSTED: 'f()' on the dispatching thread.
#[verifier::external_body]
pub fn call_f<F: Fn() + Sync>(f: &F) {
    f()
}

/// TRUSTED: 'core::hint::spin_loop()'.
#[verifier::external_body]
pub fn spin_loop() {
    core::hint::spin_loop()
}

/// TRUSTED: 'scrub_worker_stack()' (touches only the worker's own stack).
#[verifier::external_body]
pub fn scrub_worker_stack() {
}

/// TRUSTED: 'std::thread::panicking()'.
#[verifier::external_body]
pub fn thread_panicking() -> bool {
    std::thread::panicking()
}

/// TRUSTED: 'panic!("SLH-DSA worker panicked")' after the pool was released.
#[verifier::external_body]
pub fn report_worker_panic() {
    panic!("SLH-DSA worker panicked")
}

/// TRUSTED: 'std::sync::Mutex<()>'. Locking does not touch any pool atomic or
/// the job cell, so it is modelled as a no-op; only safety is proved, so the
/// mutex's role in avoiding lost wake-ups (liveness) is not modelled.
pub struct Lock {}

/// TRUSTED: 'std::sync::Condvar'. 'wait' may return at any time (spurious
/// wake-ups); every caller re-checks an atomic in a loop.
pub struct Cv {}

pub struct LockGuard {}

impl Lock {
    #[verifier::external_body]
    pub fn new() -> Lock {
        Lock {}
    }

    /// '.lock().unwrap_or_else(|e| e.into_inner())'
    #[verifier::external_body]
    pub fn lock(&self) -> LockGuard {
        LockGuard {}
    }
}

impl Cv {
    #[verifier::external_body]
    pub fn new() -> Cv {
        Cv {}
    }

    /// '.wait(g).unwrap_or_else(|e| e.into_inner())'
    #[verifier::external_body]
    pub fn wait(&self, g: LockGuard) -> LockGuard {
        g
    }

    #[verifier::external_body]
    pub fn notify_one(&self) {
    }

    #[verifier::external_body]
    pub fn notify_all(&self) {
    }
}

} // verus!
