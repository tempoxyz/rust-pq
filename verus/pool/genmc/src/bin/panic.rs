//! The job panics on the helper: the caller joins, then reports the failure.
const WORKER_SPIN: u32 = 0;
const JOIN_SPIN: u32 = 0;
include!(concat!(env!("OUT_DIR"), "/pool.rs"));
include!("../common.rs");

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let pool = leak_pool(1);
    let helpers = spawn_helpers(pool, 1);
    let shared = Shared { value: Cell::new(0), calls: Count::new(0) };
    let shared = &shared;
    let caller = pt::self_id();
    let f = || {
        assert_eq!(unsafe { *shared.value.get() }, 0);
        shared.calls.fetch_add(1, Ordering::Relaxed);
        if pt::self_id() != caller {
            panic!("job");
        }
    };
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| dispatch(pool, 1, false, &f)));
    assert!(r.is_err());
    // The helper finished with the borrowed data before the panic reached us.
    assert_eq!(shared.calls.load(Ordering::Relaxed), 2);
    unsafe { *shared.value.get() = 1 };
    assert!(!pool.busy.load(Ordering::Relaxed));
    assert!(unsafe { (*pool.job.get()).is_none() });
    for h in helpers {
        h.join().unwrap();
    }
}
