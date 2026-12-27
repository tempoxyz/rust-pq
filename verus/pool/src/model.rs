// Exec model of rust/src/pool.rs: same control flow and the same atomic
// operations in the same order; the ghost code is in proof blocks and in the
// 'ghost g => { ... }' part of each atomic. Comments 'pool.rs:N' give the line
// of the real code.
verus! {

struct_with_invariants!{
    /// pool.rs:51 'WorkerSlot' (the real Vec holds Arc<WorkerSlot>).
    pub struct WorkerSlot {
        pub state: AtomicU32<_, PoolSM::slot, _>,
        pub inst: Tracked<PoolSM::Instance>,
        pub idx: Ghost<int>,
    }

    pub open spec fn wf(&self) -> bool {
        invariant on state with (inst, idx) is (v: u32, g: PoolSM::slot) {
            &&& g.instance_id() == inst@.id()
            &&& g.key() == idx@
            &&& g.value() == v
        }
    }
}

struct_with_invariants!{
    /// pool.rs:63 'Pool'. The UnsafeCell job slot is a PCell whose permission
    /// lives in 'busy' while the pool is idle, is owned by the dispatcher while
    /// it writes, and is shared by the helpers while the job is published.
    pub struct Pool {
        pub busy: AtomicBool<_, (PoolSM::busy, Option<PointsTo<Option<Job>>>), _>,
        pub job: PCell<Option<Job>>,
        pub workers: Vec<WorkerSlot>,
        pub park_lock: Lock,
        pub park_cv: Cv,
        pub remaining: AtomicUsize<_, (PoolSM::remaining, PoolSM::retired), _>,
        pub caller_parked: AtomicBool<_, (), _>,
        pub done_lock: Lock,
        pub done_cv: Cv,
        pub inst: Tracked<PoolSM::Instance>,
    }

    pub open spec fn wf(&self) -> bool {
        invariant on busy with (inst) is (v: bool, g: (PoolSM::busy, Option<PointsTo<Option<Job>>>)) {
            &&& g.0.instance_id() == inst@.id()
            &&& g.0.value() == v
            &&& (!v ==> (g.1 is Some && g.1->0.id() == inst@.cell_id()))
        }

        invariant on remaining with (inst) is (v: usize, g: (PoolSM::remaining, PoolSM::retired)) {
            &&& g.0.instance_id() == inst@.id()
            &&& g.1.instance_id() == inst@.id()
            &&& g.0.value() == v as nat
        }

        invariant on caller_parked is (v: bool, g: ()) {
            true
        }

        predicate {
            &&& self.inst@.cell_id() == self.job.id()
            &&& self.inst@.nw() == self.workers@.len()
            // Vec<Arc<WorkerSlot>> length bound: 'n_workers * 2' cannot overflow (pool.rs:118).
            &&& self.workers@.len() < usize::MAX / 2
            &&& forall|i: int| 0 <= i < self.workers@.len() ==> {
                &&& (#[trigger] self.workers@[i]).wf()
                &&& self.workers@[i].inst@ == self.inst@
                &&& self.workers@[i].idx@ == i
            }
        }
    }
}

/// pool.rs:83 'PoolGuard'. The tracked phase token is the dispatcher's right to
/// the published epoch.
pub struct PoolGuard<'a> {
    pub pool: &'a Pool,
    pub phase: Tracked<PoolSM::phase>,
}

impl<'a> PoolGuard<'a> {
    pub open spec fn wf(&self) -> bool {
        &&& self.pool.wf()
        &&& self.phase@.instance_id() == self.pool.inst@.id()
        &&& self.phase@.value() is Published
    }

    /// pool.rs:90 'PoolGuard::claim'.
    pub fn claim<F: Fn() + Sync>(pool: &'a Pool, n_workers: usize, scrub: bool, f: &'a F) -> (r: Option<Self>)
        requires
            pool.wf(),
            1 <= n_workers <= pool.workers@.len(),
        ensures
            r matches Some(g) ==> {
                &&& g.wf()
                &&& g.pool == pool
                &&& g.phase@.value() == (Phase::Published { n: n_workers as nat, k: 0, d: closure_addr(f) })
            },
    {
        let tracked mut claimed: Option<PoolSM::phase> = None;
        let tracked mut perm_opt: Option<PointsTo<Option<Job>>> = None;
        // pool.rs:96
        let res = atomic_with_ghost!(
            &pool.busy => compare_exchange(false, true);
            returning res;
            ghost g => {
                if res is Ok {
                    let tracked ph = pool.inst.borrow().claim(&mut g.0);
                    claimed = Some(ph);
                    perm_opt = Some(g.1.tracked_take());
                }
            }
        );
        if res.is_err() {
            return None;
        }
        // pool.rs:105-117
        let (data, Tracked(lease)) = lease_new(f);
        let tracked mut perm = perm_opt.tracked_unwrap();
        pool.job.write(Tracked(&mut perm), Some(Job { data, scrub }));
        let tracked mut ph = claimed.tracked_unwrap();
        // pool.rs:119
        atomic_with_ghost!(
            &pool.remaining => store(n_workers * 2);
            ghost g => {
                let tracked r = JobRes { perm, lease };
                let ghost rr = r;
                ph = pool.inst.borrow().publish(n_workers as nat, data, rr, &mut g.0, &mut g.1, ph, r);
            }
        );
        // pool.rs:120
        atomic_with_ghost!(&pool.caller_parked => store(false); ghost g => { });
        Some(PoolGuard { pool, phase: Tracked(ph) })
    }

    /// pool.rs:130 'Drop for PoolGuard'. Returns the lease on the closure, which
    /// only exists outside the pool once every helper has retired.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn drop(self) -> (lease: Tracked<Lease>)
        requires
            self.wf(),
        ensures
            lease@.data() == ph_d(self.phase@.value()),
    {
        let PoolGuard { pool, phase: Tracked(ph0) } = self;
        let tracked mut ph = ph0;
        let ghost d = ph_d(ph.value());
        let tracked mut got: Option<JobRes> = None;
        let mut spins = 0u32;
        let mut failed = false;
        loop
            invariant_except_break
                pool.wf(),
                ph.instance_id() == pool.inst@.id(),
                ph.value() is Published,
                ph_d(ph.value()) == d,
                got is None,
            ensures
                pool.wf(),
                ph.instance_id() == pool.inst@.id(),
                ph.value() is Joined,
                got matches Some(r) && job_res_ok(r, pool.inst@.cell_id(), d),
        {
            // pool.rs:133
            let state = atomic_with_ghost!(
                &pool.remaining => load();
                returning state;
                ghost g => {
                    if state < 2 {
                        let ghost p = ph.value();
                        let tracked (Tracked(p2), Tracked(r)) =
                            pool.inst.borrow().observe_done(ph_n(p), ph_k(p), ph_d(p), &g.0, &g.1, ph);
                        ph = p2;
                        got = Some(r);
                    }
                }
            );
            if state < 2 {
                failed = state == 1;
                break;
            }
            if spins < JOIN_SPIN_ITERS {
                spin_loop();
                spins += 1;
            } else {
                // pool.rs:143-158
                atomic_with_ghost!(&pool.caller_parked => store(true); ghost g => { });
                let st = atomic_with_ghost!(&pool.remaining => load(); ghost g => { });
                if st >= 2 {
                    let mut lg = pool.done_lock.lock();
                    loop
                        invariant
                            pool.wf(),
                    {
                        let st2 = atomic_with_ghost!(&pool.remaining => load(); ghost g => { });
                        if !(st2 >= 2) {
                            break;
                        }
                        lg = pool.done_cv.wait(lg);
                    }
                }
                atomic_with_ghost!(&pool.caller_parked => store(false); ghost g => { });
            }
        }
        // pool.rs:164-167
        let tracked r = got.tracked_unwrap();
        let tracked JobRes { perm, lease } = r;
        let tracked mut perm = perm;
        pool.job.write(Tracked(&mut perm), None);
        atomic_with_ghost!(
            &pool.busy => store(false);
            ghost g => {
                pool.inst.borrow().release(&mut g.0, ph);
                g.1 = Some(perm);
            }
        );
        // pool.rs:168
        if failed && !thread_panicking() {
            report_worker_panic();
        }
        Tracked(lease)
    }
}

/// pool.rs:194 'worker_once'. 'w' is this worker thread's token for its slot.
#[verifier::exec_allows_no_decreases_clause]
pub fn worker_once(pool: &Pool, slot: &WorkerSlot, Tracked(w0): Tracked<PoolSM::worker>) -> (out: Tracked<PoolSM::worker>)
    requires
        pool.wf(),
        slot.wf(),
        slot.inst@ == pool.inst@,
        w0.instance_id() == pool.inst@.id(),
        w0.key() == slot.idx@,
        w0.value() == WState::Idle,
    ensures
        out@.instance_id() == pool.inst@.id(),
        out@.key() == slot.idx@,
        out@.value() == WState::Idle,
{
    let tracked mut w = w0;
    let ghost i = slot.idx@;
    let mut spins = 0u32;
    loop
        invariant_except_break
            pool.wf(),
            slot.wf(),
            slot.inst@ == pool.inst@,
            i == slot.idx@,
            w.instance_id() == pool.inst@.id(),
            w.key() == i,
            w.value() == WState::Idle,
        ensures
            w.instance_id() == pool.inst@.id(),
            w.key() == i,
            w.value() is Running,
    {
        // pool.rs:197
        let s = atomic_with_ghost!(
            &slot.state => load();
            returning s;
            ghost g => {
                if s == WORK_PENDING {
                    let tracked (Tracked(w2), _) = pool.inst.borrow().start_idle(i, &g, w);
                    w = w2;
                }
            }
        );
        if s == WORK_PENDING {
            break;
        }
        if spins < WORKER_SPIN_ITERS {
            spin_loop();
            spins += 1;
        } else {
            // pool.rs:205
            let r = atomic_with_ghost!(
                &slot.state => compare_exchange(IDLE_SPIN, IDLE_PARKED);
                returning r;
                ghost g => {
                    match r {
                        Result::Ok(_) => {
                            let tracked (Tracked(g2), Tracked(w2)) = pool.inst.borrow().park(i, g, w);
                            g = g2;
                            w = w2;
                        }
                        Result::Err(v) => {
                            pool.inst.borrow().idle_slot(i, v, &g, &w);
                            let tracked (Tracked(w2), _) = pool.inst.borrow().start_idle(i, &g, w);
                    w = w2;
                        }
                    }
                }
            );
            match r {
                Result::Ok(_) => {
                    // pool.rs:212-216
                    let mut guard = pool.park_lock.lock();
                    loop
                        invariant_except_break
                            pool.wf(),
                            slot.wf(),
                            slot.inst@ == pool.inst@,
                            i == slot.idx@,
                            w.instance_id() == pool.inst@.id(),
                            w.key() == i,
                            w.value() == WState::Parked,
                        ensures
                            w.instance_id() == pool.inst@.id(),
                            w.key() == i,
                            w.value() is Running,
                    {
                        let s2 = atomic_with_ghost!(
                            &slot.state => load();
                            returning s2;
                            ghost g => {
                                if s2 != IDLE_PARKED {
                                    let tracked (Tracked(w2), _) = pool.inst.borrow().start_parked(i, s2, &g, w);
                                    w = w2;
                                }
                            }
                        );
                        if s2 != IDLE_PARKED {
                            break;
                        }
                        guard = pool.park_cv.wait(guard);
                    }
                    break;
                }
                Result::Err(v) => {
                    // pool.rs:218 'Err(WORK_PENDING) => break'
                    if v == WORK_PENDING {
                        break;
                    }
                    // pool.rs:219 'Err(_) => {}': proved unreachable (falls through
                    // with the loop invariant, which needs w == Idle).
                }
            }
        }
    }

    // pool.rs:226
    let ghost r = ws_r(w.value());
    let tracked res = pool.inst.borrow().job_guard(i, r, &w);
    let job = pool.job.read(Tracked(&res.perm)).expect("pool job present");
    // pool.rs:227-239
    let panicked = catch_unwind_run_worker_job(job.data, Tracked(&res.lease));
    if panicked {
        atomic_with_ghost!(
            &pool.remaining => fetch_or(1);
            returning prev;
            ghost g => {
                lemma_or1_half(prev);
                pool.inst.borrow().panic_bit(i, r, (prev | 1usize) as nat, &mut g.0, &w);
            }
        );
    }
    // pool.rs:240
    if job.scrub {
        scrub_worker_stack();
    }
    // pool.rs:245
    atomic_with_ghost!(
        &slot.state => store(IDLE_SPIN);
        ghost g => {
            let tracked (Tracked(g2), Tracked(w2)) = pool.inst.borrow().store_spin(i, r, g, w);
            g = g2;
            w = w2;
        }
    );
    // pool.rs:246 (Rust's fetch_sub wraps; the proof shows it never does here)
    let prev = atomic_with_ghost!(
        &pool.remaining => fetch_sub_wrapping(2);
        returning prev;
        ghost g => {
            w = pool.inst.borrow().retire(i, &mut g.0, &mut g.1, w);
        }
    );
    if prev < 4 {
        let cp = atomic_with_ghost!(&pool.caller_parked => load(); ghost g => { });
        if cp {
            // pool.rs:249-250
            let _g = pool.done_lock.lock();
            pool.done_cv.notify_one();
        }
    }
    Tracked(w)
}

pub proof fn lemma_or1_half(v: usize)
    ensures
        (v | 1usize) as nat / 2 == v as nat / 2,
{
    assert((v | 1usize) / 2usize == v / 2usize) by (bit_vector);
}

/// pool.rs:254 'worker_loop'.
#[verifier::exec_allows_no_decreases_clause]
pub fn worker_loop(pool: &Pool, slot: &WorkerSlot, Tracked(w0): Tracked<PoolSM::worker>)
    requires
        pool.wf(),
        slot.wf(),
        slot.inst@ == pool.inst@,
        w0.instance_id() == pool.inst@.id(),
        w0.key() == slot.idx@,
        w0.value() == WState::Idle,
{
    let tracked mut w = w0;
    loop
        invariant
            pool.wf(),
            slot.wf(),
            slot.inst@ == pool.inst@,
            w.instance_id() == pool.inst@.id(),
            w.key() == slot.idx@,
            w.value() == WState::Idle,
    {
        let t = worker_once(pool, slot, Tracked(w));
        proof {
            w = t.get();
        }
    }
}

/// pool.rs:276 'new_pool'. Also returns one Idle token per slot; the real
/// 'ensure_workers' hands slot i (and so token i) to exactly one spawned thread.
pub fn new_pool(wanted: usize) -> (r: (Pool, Tracked<Map<int, PoolSM::worker>>))
    requires
        wanted < usize::MAX / 2,
    ensures
        r.0.wf(),
        r.0.workers@.len() == wanted,
        forall|i: int| 0 <= i < wanted ==> {
            &&& #[trigger] r.1@.dom().contains(i)
            &&& r.1@[i].instance_id() == r.0.inst@.id()
            &&& r.1@[i].key() == i
            &&& r.1@[i].value() == WState::Idle
        },
{
    let (cell, Tracked(perm)) = PCell::<Option<Job>>::new(None);
    let tracked (Tracked(inst), Tracked(busy_t), Tracked(rem_t), Tracked(ret_t), Tracked(_phase_t), Tracked(slot_m), Tracked(worker_m)) =
        PoolSM::Instance::initialize(wanted as nat, cell.id(), None);
    let tinst: Tracked<PoolSM::Instance> = Tracked(inst);
    let tracked mut slot_m = slot_m;
    let mut slots: Vec<WorkerSlot> = Vec::with_capacity(wanted);
    let mut j: usize = 0;
    while j < wanted
        invariant
            0 <= j <= wanted,
            slots@.len() == j,
            tinst@.nw() == wanted,
            slot_m.instance_id() == tinst@.id(),
            forall|k: int| j <= k < wanted ==> #[trigger] slot_m.map().dom().contains(k) && slot_m.map()[k] == IDLE_SPIN,
            forall|k: int| 0 <= k < j ==> {
                &&& (#[trigger] slots@[k]).wf()
                &&& slots@[k].inst@ == tinst@
                &&& slots@[k].idx@ == k
            },
        decreases wanted - j,
    {
        assert(slot_m.map().dom().contains(j as int));
        let tracked t = slot_m.remove(j as int);
        let st = AtomicU32::new(Ghost((tinst, Ghost(j as int))), IDLE_SPIN, Tracked(t));
        slots.push(WorkerSlot { state: st, inst: Tracked(tinst.borrow().clone()), idx: Ghost(j as int) });
        j += 1;
    }
    let pool = Pool {
        busy: AtomicBool::new(Ghost(tinst), false, Tracked((busy_t, Some(perm)))),
        job: cell,
        workers: slots,
        park_lock: Lock::new(),
        park_cv: Cv::new(),
        remaining: AtomicUsize::new(Ghost(tinst), 0, Tracked((rem_t, ret_t))),
        caller_parked: AtomicBool::new(Ghost(()), false, Tracked(())),
        done_lock: Lock::new(),
        done_cv: Cv::new(),
        inst: tinst,
    };
    (pool, Tracked(worker_m.into_map()))
}

/// pool.rs:335 'dispatch'.
pub fn dispatch<F: Fn() + Sync>(pool: &Pool, n_workers: usize, scrub: bool, f: &F)
    requires
        pool.wf(),
        n_workers <= pool.workers@.len(),
{
    if n_workers == 0 {
        call_f(f);
        return;
    }
    let guard = match PoolGuard::claim(pool, n_workers, scrub, f) {
        Some(g) => g,
        None => {
            // Pool busy (concurrent or re-entrant caller): run inline.
            call_f(f);
            return;
        }
    };
    let PoolGuard { pool: gp, phase: Tracked(ph0) } = guard;
    let tracked mut ph = ph0;
    let mut need_notify = false;
    // pool.rs:346 'for slot in &pool.workers[..n_workers]'
    let mut idx: usize = 0;
    while idx < n_workers
        invariant
            pool.wf(),
            gp == pool,
            idx <= n_workers <= pool.workers@.len(),
            ph.instance_id() == pool.inst@.id(),
            ph.value() == (Phase::Published { n: n_workers as nat, k: idx as nat, d: closure_addr(f) }),
        decreases n_workers - idx,
    {
        let slot = &pool.workers[idx];
        // pool.rs:347
        let prev = atomic_with_ghost!(
            &slot.state => swap(WORK_PENDING);
            ghost g => {
                let tracked (Tracked(p2), Tracked(g2)) =
                    pool.inst.borrow().signal(n_workers as nat, idx as nat, closure_addr(f), ph, g);
                ph = p2;
                g = g2;
            }
        );
        if prev == IDLE_PARKED {
            need_notify = true;
        }
        idx += 1;
    }
    if need_notify {
        let _lock = pool.park_lock.lock();
        pool.park_cv.notify_all();
    }
    call_f(f);
    // pool.rs:358 '_guard' drops: joins all helpers. The borrow of 'f' ends
    // only with the lease handed back.
    let guard = PoolGuard { pool: gp, phase: Tracked(ph) };
    let lease = guard.drop();
    lease_end(f, lease);
}

/// pool.rs:325 'execute' ('spawned' = number of worker threads started).
pub fn execute<F: Fn() + Sync>(pool: &Pool, spawned: usize, max_threads: usize, scrub: bool, f: &F)
    requires
        pool.wf(),
        spawned <= pool.workers@.len(),
{
    if max_threads <= 1 {
        call_f(f);
        return;
    }
    let n_workers = if max_threads - 1 < spawned { max_threads - 1 } else { spawned };
    dispatch(pool, n_workers, scrub, f);
}

} // verus!
