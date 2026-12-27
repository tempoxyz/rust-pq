//! Two callers race for one helper. A caller that finds the pool busy runs
//! inline; one that wins (possibly both, one after the other) uses the helper.
const WORKER_SPIN: u32 = 0;
const JOIN_SPIN: u32 = 0;
include!(concat!(env!("OUT_DIR"), "/pool.rs"));
include!("../common.rs");

fn caller(pool: &'static Pool) -> usize {
    let mine = Count::new(0);
    dispatch(pool, 1, false, &|| {
        mine.fetch_add(1, Ordering::Relaxed);
    });
    mine.load(Ordering::Relaxed)
}

fn main() {
    let pool = leak_pool(1);
    let helpers = spawn_helpers(pool, 2);
    static OTHER: Count = Count::new(0);
    let other = pt::spawn(move || OTHER.store(caller(pool), Ordering::Relaxed));
    let a = caller(pool);
    other.join().unwrap();
    let b = OTHER.load(Ordering::Relaxed);
    // Winners ran f on the caller and the helper, losers only inline.
    assert!(matches!((a, b), (2, 1) | (1, 2) | (2, 2)), "{a} {b}");
    if a + b == 3 {
        // Only one caller won: hand the helper its second job.
        let shared = Shared { value: Cell::new(0), calls: Count::new(0) };
        epoch(pool, &shared, 1, false, 0);
    }
    for h in helpers {
        h.join().unwrap();
    }
}
