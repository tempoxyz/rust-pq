// Shared scenario scaffolding, included by each bin after pool.rs.
use core::cell::UnsafeCell as Cell;
use core::sync::atomic::AtomicUsize as Count;

/// Borrowed caller data: helpers read it non-atomically inside the job and the
/// caller overwrites it non-atomically after dispatch returns. Any helper read
/// that is not ordered before the overwrite is a data race GenMC reports.
pub struct Shared {
    pub value: Cell<u64>,
    pub calls: Count,
}
unsafe impl Sync for Shared {}

pub fn leak_pool(n: usize) -> &'static Pool {
    Box::leak(Box::new(new_pool(n)))
}

/// Run `jobs` rounds of the worker protocol on every slot, on its own thread.
pub fn spawn_helpers(pool: &'static Pool, jobs: usize) -> Vec<pt::Joiner> {
    (0..pool.workers.len())
        .map(|i| {
            let slot = Arc::clone(&pool.workers[i]);
            pt::spawn(move || {
                for _ in 0..jobs {
                    worker_once(pool, &slot);
                }
            })
        })
        .collect()
}

/// One epoch: every caller-visible effect of `dispatch` is checked.
pub fn epoch(pool: &Pool, shared: &Shared, n: usize, scrub: bool, expect: u64) {
    shared.calls.store(0, Ordering::Relaxed);
    let f = || {
        assert_eq!(unsafe { *shared.value.get() }, expect);
        shared.calls.fetch_add(1, Ordering::Relaxed);
    };
    dispatch(pool, n, scrub, &f);
    // Join must have made every helper's call visible.
    assert_eq!(shared.calls.load(Ordering::Relaxed), n + 1);
    unsafe { *shared.value.get() = expect + 1 };
    assert!(!pool.busy.load(Ordering::Relaxed));
    assert!(unsafe { (*pool.job.get()).is_none() });
}

/// Condition variable for GenMC: the futex condvar in std is unsupported there.
/// `notify_*` bumps a sequence number; `wait` reads it under the mutex,
/// unlocks, and continues only in executions where a later notify is visible
/// (no spurious wakeups). Both pool notify sites hold the mutex, so a waiter
/// that read the old number before unlocking always sees the bump. A missing
/// notify shows up as blocked executions, which GenMC counts but does not
/// report as an error.
mod sync {
    use core::sync::atomic::{AtomicU64, Ordering::SeqCst};
    use std::sync::{LockResult, MutexGuard};

    unsafe extern "Rust" {
        fn miri_genmc_assume(condition: bool);
    }

    pub struct Mutex<T> {
        inner: std::sync::Mutex<T>,
    }

    pub struct Guard<'a, T> {
        lock: &'a Mutex<T>,
        _held: MutexGuard<'a, T>,
    }

    impl<T> Mutex<T> {
        pub fn new(v: T) -> Self {
            Self { inner: std::sync::Mutex::new(v) }
        }
        pub fn lock(&self) -> LockResult<Guard<'_, T>> {
            let held = self.inner.lock().unwrap_or_else(|e| e.into_inner());
            Ok(Guard { lock: self, _held: held })
        }
    }

    pub struct Condvar {
        seq: AtomicU64,
    }

    impl Condvar {
        pub fn new() -> Self {
            Self { seq: AtomicU64::new(0) }
        }
        pub fn wait<'a, T>(&self, guard: Guard<'a, T>) -> LockResult<Guard<'a, T>> {
            let seen = self.seq.load(SeqCst);
            let lock = guard.lock;
            drop(guard);
            unsafe { miri_genmc_assume(self.seq.load(SeqCst) != seen) };
            lock.lock()
        }
        pub fn notify_one(&self) {
            self.seq.fetch_add(1, SeqCst);
        }
        pub fn notify_all(&self) {
            self.seq.fetch_add(1, SeqCst);
        }
    }
}


/// Raw pthreads: Miri-GenMC crashes on a second `std::thread::spawn` (an
/// internal atomic pointer it cannot map back), but runs pthread_create.
pub mod pt {
    type PthreadT = u64;
    unsafe extern "C" {
        fn pthread_create(
            t: *mut PthreadT,
            attr: *const u8,
            f: extern "C" fn(*mut u8) -> *mut u8,
            arg: *mut u8,
        ) -> i32;
        fn pthread_join(t: PthreadT, ret: *mut *mut u8) -> i32;
        fn pthread_self() -> PthreadT;
    }

    pub struct Joiner(PthreadT);

    extern "C" fn start(arg: *mut u8) -> *mut u8 {
        let f = unsafe { Box::from_raw(arg as *mut Box<dyn FnOnce() + Send>) };
        f();
        core::ptr::null_mut()
    }

    pub fn spawn(f: impl FnOnce() + Send + 'static) -> Joiner {
        let boxed: Box<Box<dyn FnOnce() + Send>> = Box::new(Box::new(f));
        let mut t = 0;
        let rc = unsafe {
            pthread_create(&mut t, core::ptr::null(), start, Box::into_raw(boxed) as *mut u8)
        };
        assert_eq!(rc, 0);
        Joiner(t)
    }

    impl Joiner {
        pub fn join(self) -> Result<(), ()> {
            let rc = unsafe { pthread_join(self.0, core::ptr::null_mut()) };
            if rc == 0 { Ok(()) } else { Err(()) }
        }
    }

    pub fn self_id() -> u64 {
        unsafe { pthread_self() }
    }
}

