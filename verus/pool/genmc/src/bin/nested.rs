//! The job itself calls dispatch again, on the caller and on the helper: both
//! nested calls find the pool busy and run inline.
const WORKER_SPIN: u32 = 0;
const JOIN_SPIN: u32 = 0;
include!(concat!(env!("OUT_DIR"), "/pool.rs"));
include!("../common.rs");

fn main() {
    let pool = leak_pool(1);
    let helpers = spawn_helpers(pool, 1);
    let calls = Count::new(0);
    let f = || {
        calls.fetch_add(1, Ordering::Relaxed);
        dispatch(pool, 1, false, &|| {
            calls.fetch_add(1, Ordering::Relaxed);
        });
    };
    dispatch(pool, 1, false, &f);
    assert_eq!(calls.load(Ordering::Relaxed), 4);
    for h in helpers {
        h.join().unwrap();
    }
}
