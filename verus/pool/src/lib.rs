//! Verus model of rust/src/pool.rs. See ../README.md for what is proved, the
//! line-by-line correspondence with the real code, and the trusted steps.
#![allow(unused_imports)]
#![allow(non_snake_case)]
#![allow(non_camel_case_types)]
#![allow(unused_variables)]
#![allow(unused_mut)]
#![allow(dead_code)]

use verus_builtin::*;
use verus_builtin_macros::*;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::atomic_ghost::*;
use vstd::cell::pcell::{PCell, PointsTo};
use vstd::cell::CellId;
use vstd::map::*;
use vstd::prelude::*;
use vstd::set_lib::*;

pub mod shims;
use shims::*;

verus! {

pub const IDLE_SPIN: u32 = 0;
pub const IDLE_PARKED: u32 = 1;
pub const WORK_PENDING: u32 = 2;
pub const WORKER_SPIN_ITERS: u32 = 1024;
pub const JOIN_SPIN_ITERS: u32 = 256;

/// The real 'Job' also has 'call: unsafe fn(*const ())' (= 'trampoline::<F>').
/// Verus has no function-pointer types, so 'call' is folded into the trusted
/// 'catch_unwind_run_worker_job' shim. 'data' and 'call' are written together at
/// the single write site in 'claim'.
#[derive(Clone, Copy)]
pub struct Job {
    pub data: *const (),
    pub scrub: bool,
}

/// What a published job lends to the helpers: read access to the job cell and
/// the lease on the dispatcher's closure.
pub tracked struct JobRes {
    pub tracked perm: PointsTo<Option<Job>>,
    pub tracked lease: Lease,
}

pub open spec fn job_res_ok(r: JobRes, cell: CellId, d: *const ()) -> bool {
    &&& r.perm.id() == cell
    &&& r.perm.value() is Some
    &&& r.perm.value()->0.data == d
    &&& r.lease.data() == d
}

pub ghost enum Phase {
    /// 'busy' CAS succeeded; job not yet published.
    Claimed,
    /// Job for closure 'd' published for 'n' helpers; slots '0..k' swapped to WORK_PENDING.
    Published { n: nat, k: nat, d: *const () },
    /// Join observed 'remaining < 2'; job withdrawn.
    Joined,
}

pub open spec fn ph_n(p: Phase) -> nat {
    match p { Phase::Published { n, .. } => n, _ => 0 }
}
pub open spec fn ph_k(p: Phase) -> nat {
    match p { Phase::Published { k, .. } => k, _ => 0 }
}
pub open spec fn ph_d(p: Phase) -> *const () {
    match p { Phase::Published { d, .. } => d, _ => arbitrary() }
}

pub ghost enum WState {
    /// In 'worker_once' before observing WORK_PENDING (or between calls).
    Idle,
    /// CAS IDLE_SPIN -> IDLE_PARKED succeeded.
    Parked,
    /// Observed WORK_PENDING; borrowing the published job 'r'.
    Running { r: JobRes },
    /// Stored IDLE_SPIN; 'fetch_sub' not yet done.
    Stored,
}

pub open spec fn ws_r(w: WState) -> JobRes {
    match w { WState::Running { r } => r, _ => arbitrary() }
}

pub open spec fn ws_ok(w: WState, s: u32, job: Option<JobRes>) -> bool {
    match w {
        WState::Idle => s == IDLE_SPIN || s == WORK_PENDING,
        WState::Parked => s == IDLE_PARKED || s == WORK_PENDING,
        WState::Running { r } => s == WORK_PENDING && job == Some(r),
        WState::Stored => s == IDLE_SPIN,
    }
}

/// Helper 'i' is taking part in the current epoch.
pub open spec fn active(w: WState, s: u32) -> bool {
    s == WORK_PENDING || w is Running || w is Stored
}

} // verus!

tokenized_state_machine!{
PoolSM {
    fields {
        #[sharding(constant)]
        pub nw: nat,

        #[sharding(constant)]
        pub cell_id: CellId,

        #[sharding(variable)]
        pub busy: bool,

        /// Value of 'Pool::remaining'.
        #[sharding(variable)]
        pub remaining: nat,

        /// Helpers whose 'fetch_sub' happened in the current epoch.
        #[sharding(variable)]
        pub retired: Set<int>,

        #[sharding(option)]
        pub phase: Option<Phase>,

        #[sharding(map)]
        pub slot: Map<int, u32>,

        #[sharding(map)]
        pub worker: Map<int, WState>,

        #[sharding(storage_option)]
        pub job: Option<JobRes>,
    }

    #[invariant]
    pub fn inv_domains(&self) -> bool {
        &&& forall|i: int| (0 <= i < self.nw) <==> #[trigger] self.slot.dom().contains(i)
        &&& forall|i: int| (0 <= i < self.nw) <==> #[trigger] self.worker.dom().contains(i)
    }

    #[invariant]
    pub fn inv_busy(&self) -> bool {
        self.busy <==> self.phase is Some
    }

    #[invariant]
    pub fn inv_ws(&self) -> bool {
        forall|i: int| #[trigger] self.worker.dom().contains(i) ==> ws_ok(self.worker[i], self.slot[i], self.job)
    }

    #[invariant]
    pub fn inv_phase(&self) -> bool {
        match self.phase {
            Some(Phase::Published { n, k, d }) => {
                &&& 1 <= n <= self.nw
                &&& k <= n
                &&& self.job is Some
                &&& job_res_ok(self.job->0, self.cell_id, d)

                &&& (forall|i: int| #[trigger] self.retired.contains(i) ==> 0 <= i < k)
                &&& self.remaining / 2 + self.retired.len() == n
                &&& (forall|i: int| #[trigger] self.worker.dom().contains(i) && active(self.worker[i], self.slot[i])
                        ==> (0 <= i < k && !self.retired.contains(i)))
            }
            _ => {
                &&& self.job is None
                &&& (forall|i: int| #[trigger] self.worker.dom().contains(i) ==> !active(self.worker[i], self.slot[i]))
            }
        }
    }

    init!{
        initialize(nw: nat, cell_id: CellId) {
            init nw = nw;
            init cell_id = cell_id;
            init busy = false;
            init remaining = 0;
            init retired = Set::empty();
            init phase = None;
            init slot = Map::new(set_int_range(0, nw as int), |i: int| IDLE_SPIN);
            init worker = Map::new(set_int_range(0, nw as int), |i: int| WState::Idle);
            init job = None;
        }
    }

    // ---------------- dispatcher ----------------

    /// 'busy.compare_exchange(false, true)' succeeded.
    transition!{
        claim() {
            require(!pre.busy);
            update busy = true;
            add phase += Some(Phase::Claimed);
        }
    }

    /// 'remaining.store(2 * n)'; the job already written to the cell is published.
    transition!{
        publish(n: nat, d: *const (), r: JobRes) {
            require(1 <= n <= pre.nw);
            require(job_res_ok(r, pre.cell_id, d));
            update remaining = 2 * n;
            update retired = Set::empty();
            remove phase -= Some(Phase::Claimed);
            add phase += Some(Phase::Published { n, k: 0, d });
            deposit job += Some(r);
        }
    }

    /// 'workers[k].state.swap(WORK_PENDING)'.
    transition!{
        signal(n: nat, k: nat, d: *const ()) {
            require(k < n);
            remove phase -= Some(Phase::Published { n, k, d });
            add phase += Some(Phase::Published { n, k: k + 1, d });
            remove slot -= [k as int => let prev];
            add slot += [k as int => WORK_PENDING];
            assert(prev == IDLE_SPIN || prev == IDLE_PARKED) by {
                assert(pre.worker.dom().contains(k as int));
            };
        }
    }

    /// Join loop observed 'remaining < 2': all n helpers retired; withdraw the job.
    transition!{
        observe_done(n: nat, k: nat, d: *const ()) {
            require(pre.remaining < 2);
            remove phase -= Some(Phase::Published { n, k, d });
            add phase += Some(Phase::Joined);
            withdraw job -= Some(let r);
            assert(job_res_ok(r, pre.cell_id, d));
            assert(k == n && pre.retired =~= set_int_range(0, n as int)) by {
                lemma_retired_full(pre.retired, n as int, k as int);
            };
        }
    }

    /// 'busy.store(false)'.
    transition!{
        release() {
            update busy = false;
            remove phase -= Some(Phase::Joined);
        }
    }

    // ---------------- workers ----------------

    /// CAS IDLE_SPIN -> IDLE_PARKED succeeded.
    transition!{
        park(i: int) {
            remove slot -= [i => IDLE_SPIN];
            add slot += [i => IDLE_PARKED];
            remove worker -= [i => WState::Idle];
            add worker += [i => WState::Parked];
        }
    }

    /// Spinning worker observed WORK_PENDING (load, or failed CAS).
    transition!{
        start_idle(i: int) {
            have slot >= [i => WORK_PENDING];
            remove worker -= [i => WState::Idle];
            birds_eye let r = pre.job->0;
            add worker += [i => WState::Running { r }];
        }
    }

    /// Parked worker observed a value other than IDLE_PARKED.
    transition!{
        start_parked(i: int, s: u32) {
            require(s != IDLE_PARKED);
            have slot >= [i => s];
            remove worker -= [i => WState::Parked];
            birds_eye let r = pre.job->0;
            add worker += [i => WState::Running { r }];
            assert(s == WORK_PENDING);
        }
    }

    /// A spinning worker's CAS IDLE_SPIN -> IDLE_PARKED can only fail with WORK_PENDING.
    property!{
        idle_slot(i: int, s: u32) {
            have slot >= [i => s];
            have worker >= [i => WState::Idle];
            assert(s == IDLE_SPIN || s == WORK_PENDING);
        }
    }

    /// A running worker may read the job cell and call through the lease.
    property!{
        job_guard(i: int, r: JobRes) {
            have worker >= [i => WState::Running { r }];
            guard job >= Some(r);
            assert(r.perm.id() == pre.cell_id && r.perm.value() is Some
                && r.lease.data() == r.perm.value()->0.data);
        }
    }

    /// 'remaining.fetch_or(1)' after a helper panicked (keeps the count).
    transition!{
        panic_bit(i: int, r: JobRes, v: nat) {
            require(v / 2 == pre.remaining / 2);
            update remaining = v;
            have worker >= [i => WState::Running { r }];
        }
    }

    /// 'slot.state.store(IDLE_SPIN)'.
    transition!{
        store_spin(i: int, r: JobRes) {
            remove slot -= [i => let s];
            add slot += [i => IDLE_SPIN];
            remove worker -= [i => WState::Running { r }];
            add worker += [i => WState::Stored];
            assert(s == WORK_PENDING);
        }
    }

    /// 'remaining.fetch_sub(2)'.
    transition!{
        retire(i: int) {
            remove worker -= [i => WState::Stored];
            add worker += [i => WState::Idle];
            assert(pre.remaining >= 2 && !pre.retired.contains(i)) by {
                assert(pre.worker.dom().contains(i));
                assert(active(pre.worker[i], pre.slot[i]));
                match pre.phase {
                    Some(Phase::Published { n, k, d }) => {
                        lemma_retired_bound(pre.retired, k as int, i);
                    }
                    _ => { }
                }
            };
            update remaining = (pre.remaining - 2) as nat;
            update retired = pre.retired.insert(i);
        }
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self, nw: nat, cell_id: CellId) { }

    #[inductive(claim)]
    fn claim_inductive(pre: Self, post: Self) { }

    #[inductive(publish)]
    fn publish_inductive(pre: Self, post: Self, n: nat, d: *const (), r: JobRes) {
        assert forall|i: int| #[trigger] post.worker.dom().contains(i)
            implies ws_ok(post.worker[i], post.slot[i], post.job) by {
            assert(pre.worker.dom().contains(i));
            assert(!active(pre.worker[i], pre.slot[i]));
        }
    }

    #[inductive(signal)]
    fn signal_inductive(pre: Self, post: Self, n: nat, k: nat, d: *const ()) {
        let ki = k as int;
        assert(pre.worker.dom().contains(ki));
        assert(!pre.retired.contains(ki));
        assert forall|i: int| #[trigger] post.worker.dom().contains(i)
            implies ws_ok(post.worker[i], post.slot[i], post.job) by {
            assert(pre.worker.dom().contains(i));
        }
        assert forall|i: int| #[trigger] post.worker.dom().contains(i) && active(post.worker[i], post.slot[i])
            implies (0 <= i < k + 1 && !post.retired.contains(i)) by {
            assert(pre.worker.dom().contains(i));
        }
    }

    #[inductive(observe_done)]
    fn observe_done_inductive(pre: Self, post: Self, n: nat, k: nat, d: *const ()) {
        lemma_retired_full(pre.retired, n as int, k as int);
        assert forall|i: int| #[trigger] post.worker.dom().contains(i)
            implies !active(post.worker[i], post.slot[i]) by {
            assert(pre.worker.dom().contains(i));
            if active(pre.worker[i], pre.slot[i]) {
                assert(set_int_range(0, n as int).contains(i));
            }
        }
        assert forall|i: int| #[trigger] post.worker.dom().contains(i)
            implies ws_ok(post.worker[i], post.slot[i], post.job) by {
            assert(pre.worker.dom().contains(i));
            assert(ws_ok(pre.worker[i], pre.slot[i], pre.job));
        }
    }

    #[inductive(release)]
    fn release_inductive(pre: Self, post: Self) { }

    #[inductive(park)]
    fn park_inductive(pre: Self, post: Self, i: int) {
        assert(pre.worker.dom().contains(i));
        assert forall|j: int| #[trigger] post.worker.dom().contains(j)
            implies ws_ok(post.worker[j], post.slot[j], post.job) by {
            assert(pre.worker.dom().contains(j));
        }
        match post.phase {
            Some(Phase::Published { n, k, d }) => {
                assert forall|j: int| #[trigger] post.worker.dom().contains(j) && active(post.worker[j], post.slot[j])
                    implies (0 <= j < k && !post.retired.contains(j)) by {
                    assert(pre.worker.dom().contains(j));
                }
            }
            _ => {
                assert forall|j: int| #[trigger] post.worker.dom().contains(j)
                    implies !active(post.worker[j], post.slot[j]) by {
                    assert(pre.worker.dom().contains(j));
                }
            }
        }
    }

    #[inductive(start_idle)]
    fn start_idle_inductive(pre: Self, post: Self, i: int) {
        assert(pre.worker.dom().contains(i));
        assert(active(pre.worker[i], pre.slot[i]));
        assert forall|j: int| #[trigger] post.worker.dom().contains(j)
            implies ws_ok(post.worker[j], post.slot[j], post.job) by {
            assert(pre.worker.dom().contains(j));
        }
        match post.phase {
            Some(Phase::Published { n, k, d }) => {
                assert forall|j: int| #[trigger] post.worker.dom().contains(j) && active(post.worker[j], post.slot[j])
                    implies (0 <= j < k && !post.retired.contains(j)) by {
                    assert(pre.worker.dom().contains(j));
                }
            }
            _ => { }
        }
    }

    #[inductive(start_parked)]
    fn start_parked_inductive(pre: Self, post: Self, i: int, s: u32) {
        assert(pre.worker.dom().contains(i));
        assert(active(pre.worker[i], pre.slot[i]));
        assert forall|j: int| #[trigger] post.worker.dom().contains(j)
            implies ws_ok(post.worker[j], post.slot[j], post.job) by {
            assert(pre.worker.dom().contains(j));
        }
        match post.phase {
            Some(Phase::Published { n, k, d }) => {
                assert forall|j: int| #[trigger] post.worker.dom().contains(j) && active(post.worker[j], post.slot[j])
                    implies (0 <= j < k && !post.retired.contains(j)) by {
                    assert(pre.worker.dom().contains(j));
                }
            }
            _ => { }
        }
    }

    #[inductive(panic_bit)]
    fn panic_bit_inductive(pre: Self, post: Self, i: int, r: JobRes, v: nat) {
        assert(pre.worker.dom().contains(i));
    }

    #[inductive(store_spin)]
    fn store_spin_inductive(pre: Self, post: Self, i: int, r: JobRes) {
        assert(pre.worker.dom().contains(i));
        assert(active(pre.worker[i], pre.slot[i]));
        assert forall|j: int| #[trigger] post.worker.dom().contains(j)
            implies ws_ok(post.worker[j], post.slot[j], post.job) by {
            assert(pre.worker.dom().contains(j));
        }
        match post.phase {
            Some(Phase::Published { n, k, d }) => {
                assert forall|j: int| #[trigger] post.worker.dom().contains(j) && active(post.worker[j], post.slot[j])
                    implies (0 <= j < k && !post.retired.contains(j)) by {
                    assert(pre.worker.dom().contains(j));
                }
            }
            _ => { }
        }
    }

    #[inductive(retire)]
    fn retire_inductive(pre: Self, post: Self, i: int) {
        assert(pre.worker.dom().contains(i));
        assert(active(pre.worker[i], pre.slot[i]));
        assert forall|j: int| #[trigger] post.worker.dom().contains(j)
            implies ws_ok(post.worker[j], post.slot[j], post.job) by {
            assert(pre.worker.dom().contains(j));
        }
        match post.phase {
            Some(Phase::Published { n, k, d }) => {
                assert forall|j: int| #[trigger] post.worker.dom().contains(j) && active(post.worker[j], post.slot[j])
                    implies (0 <= j < k && !post.retired.contains(j)) by {
                    assert(pre.worker.dom().contains(j));
                }
            }
            _ => { }
        }
    }
}
}

verus! {

/// If 's' is a finite subset of '[0, k)', 'k <= n' and '|s| == n', then 'k == n'
/// and 's == [0, n)'.
pub proof fn lemma_retired_full(s: Set<int>, n: int, k: int)
    requires

        0 <= k <= n,
        forall|i: int| #[trigger] s.contains(i) ==> 0 <= i < k,
        s.len() == n,
    ensures
        k == n,
        s =~= set_int_range(0, n),
{
    lemma_int_range(0, k);
    assert(s.subset_of(set_int_range(0, k)));
    lemma_len_subset(s, set_int_range(0, k));
    lemma_int_range(0, n);
    if !(s =~= set_int_range(0, n)) {
        let x = choose|x: int| set_int_range(0, n).contains(x) && !s.contains(x);
        assert(s.subset_of(set_int_range(0, n).remove(x)));
        lemma_len_subset(s, set_int_range(0, n).remove(x));
    }
}

/// A finite subset of '[0, k)' missing 'i' has fewer than 'k' elements.
pub proof fn lemma_retired_bound(s: Set<int>, k: int, i: int)
    requires

        0 <= i < k,
        forall|j: int| #[trigger] s.contains(j) ==> 0 <= j < k,
        !s.contains(i),
    ensures
        s.len() < k,
{
    lemma_int_range(0, k);
    assert(s.subset_of(set_int_range(0, k).remove(i)));
    lemma_len_subset(s, set_int_range(0, k).remove(i));
}

} // verus!

include!("model.rs");
