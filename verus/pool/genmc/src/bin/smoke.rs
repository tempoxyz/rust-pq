//! Baseline: one helper, one epoch, spin path only where possible.
const WORKER_SPIN: u32 = 0;
const JOIN_SPIN: u32 = 0;
include!(concat!(env!("OUT_DIR"), "/pool.rs"));
include!("../common.rs");

fn main() {
    let pool = leak_pool(1);
    let helpers = spawn_helpers(pool, 1);
    let shared = Shared { value: Cell::new(0), calls: Count::new(0) };
    epoch(pool, &shared, 1, false, 0);
    for h in helpers {
        h.join().unwrap();
    }
}
