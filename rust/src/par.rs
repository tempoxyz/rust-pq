//! Work distribution over the rayon global thread pool.

use core::sync::atomic::{AtomicUsize, Ordering};
use rayon::prelude::*;

/// Number of threads parallel operations will use.
pub(crate) fn threads() -> usize {
    rayon::current_num_threads()
}

/// Run `job(i)` for every `i` in `0..n` on the rayon global pool and return once
/// all have finished. Indices are claimed in increasing order, one at a time, so
/// callers that sort their work largest-first get longest-job-first scheduling.
///
/// From outside the pool this wakes every worker at once (`spawn_broadcast`)
/// rather than one per stolen task, and the caller claims jobs alongside them,
/// which keeps sub-millisecond operations from paying for a chain of wakeups. Inside a rayon task it falls back to a parallel
/// iterator so nested callers compose with the surrounding work.
pub(crate) fn for_each_index<F: Fn(usize) + Sync>(n: usize, job: F) {
    if rayon::current_thread_index().is_some() {
        (0..n).into_par_iter().with_max_len(1).for_each(&job);
        return;
    }
    let next = AtomicUsize::new(0);
    let work = || loop {
        let i = next.fetch_add(1, Ordering::Relaxed);
        if i >= n {
            break;
        }
        job(i);
    };
    // The calling thread claims jobs too, so it starts immediately instead of
    // idling until the first worker wakes.
    rayon::in_place_scope(|s| {
        s.spawn_broadcast(|_, _| work());
        work();
    });
}
