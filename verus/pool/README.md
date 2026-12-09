# Worker pool: Verus model and GenMC checks

Two checks cover the protocol in [`rust/src/pool.rs`](../../rust/src/pool.rs):

- `src/`: a [Verus](https://github.com/verus-lang/verus) model of the non-test
  code with the same control flow and atomic operations, proved with a
  tokenized state machine (`PoolSM` in `src/lib.rs`). Run
  `VERUS=/path/to/verus ./scripts/check-pool-verus.sh` (Verus
  0.2026.12.06.d8ac11a; 49 verified, 0 errors in about 2 s).
- `genmc/`: bounded model checking of the real `pool.rs` (copied by
  `genmc/build.rs`) with Miri-GenMC under the Rust memory model. Run
  `MIRI_TOOLCHAIN=miri ./scripts/check-pool-genmc.sh`, where `miri` is a
  toolchain with Miri built by `./miri install --features=genmc`.

## Proved in Verus

Verus atomics are sequentially consistent, so these hold for SC executions of
the model. Weak-memory behaviour is covered by the GenMC runs and the Lean and
herd7 checks listed below, not by Verus.

- The job cell is data-race free. Its `PointsTo` permission lives in the
  `busy` invariant while the pool is idle, moves to the dispatcher on a
  successful `claim` CAS, is shared read-only with helpers that observed
  `WORK_PENDING`, and returns to the invariant only after the join.
- A helper reads the job only while it is published, so
  `expect("pool job present")` cannot fail, and it calls the closure of the
  current dispatch: the lease it passes to the call has `data == f`.
- The dispatcher's `swap(WORK_PENDING)` never sees `WORK_PENDING`, so no slot
  is dispatched twice. A failed park CAS sees only `WORK_PENDING` (the
  `Err(_) => {}` arm is unreachable), and a parked helper only wakes to
  `WORK_PENDING`.
- `n_workers * 2` cannot overflow and `fetch_sub(2)` never wraps. Each helper
  retires at most once per dispatch, and the join loop exits only when all
  `n` helpers have retired. The panic bit never changes the count.
- No helper holds the job or the lease after `PoolGuard` drops, and the
  dispatcher's borrow of `f` ends only after the lease comes back.
- Nested and concurrent `dispatch` calls that lose the `busy` CAS run `f`
  inline without touching the pool.

## Model deviations

`src/model.rs` cites the `pool.rs` line for each step. It differs from the
code only where Verus needs it:

- `for slot in &workers[..n]` is a while-index loop, `loop { break value }`
  uses a mutable result, and `while load == PARKED { wait }` is a
  loop with `break`.
- `Vec<Arc<WorkerSlot>>` is `Vec<WorkerSlot>`, and `fetch_sub` is
  `fetch_sub_wrapping` (the Rust operation wraps; the proof shows it never
  does).
- `Job::call` (`trampoline::<F>`) is folded into the call shim.
- `check-pool-verus.sh` pins the sha256 of the non-test part of `pool.rs` and
  fails when it changes, so the model is re-checked by hand after every edit.

## Trusted

Everything in `src/shims.rs` is `external_body`, and the check script rejects
`external_body`, `assume` or `admit` in the other files:

- the closure erasure in `claim` and its ghost lease, the
  `catch_unwind(run_worker_job)` call and payload drop, the caller's `f()`,
  `spin_loop`, `scrub_worker_stack`, `thread::panicking` and the final
  `panic!`;
- `Mutex` and `Condvar` as no-ops where `wait` may return at any time.
  Safety does not depend on them; wake-ups and progress are not modelled.
- the global `OnceLock` pool and `ensure_workers`, which start one thread per
  slot and each run `worker_loop` with that slot only.

Verus does not model unwinding, so the `PoolGuard` drop during a panic in
`f` is checked only by GenMC (`unwind`) and the existing MIR checks.

## GenMC

`genmc/build.rs` extracts the non-test part of `pool.rs`, replaces
`WORKER_SPIN_ITERS` and `JOIN_SPIN_ITERS` with per-scenario values (0 or 1)
and fails if any rewrite stops matching. Each scenario runs helpers through
`worker_once` a fixed number of times, checks that every call has finished
when `dispatch` returns, and overwrites the borrowed data non-atomically
afterwards, so a helper read that is not ordered before the join is reported
as a data race.

| Scenario | Setup | Executions |
|---|---|---|
| `smoke` | 1 helper, 1 dispatch | 90 |
| `nested` | job calls `dispatch` on caller and helper | 270 |
| `unwind` | job panics on the caller; guard joins while unwinding | 182 |
| `panic` | job panics on the helper; caller reports it after the join | 1,629 |
| `park` | 2 helpers, both park, caller parks | 9,520 |
| `reuse` | 1 helper, 2 dispatches reusing the job cell | 10,542 |
| `spin` | 1 helper, 2 dispatches, spin then park on both sides | 19,652 |
| `contend` | 2 callers race for the pool | 41,175 |

All report no errors (the full run takes about 15 minutes, mostly `contend`). The script also builds six mutants, each
weakening one ordering (publish swap, poll load, retire `fetch_sub`, join
load, `busy` release, `busy` acquire); GenMC reports a data race for each.

Limits of these runs:

- Bounded: at most 2 helpers and 2 dispatches, spin bounds of 0 or 1.
- GenMC cannot run the futex `Condvar` in std. `genmc/src/common.rs` replaces
  it with a sequence-number model without spurious wake-ups. A lost wake-up
  shows up only as blocked executions, which GenMC does not report, so these
  runs check safety and not progress. A mutant that stores `IDLE_SPIN` after
  the retiring `fetch_sub` is not caught here for that reason.
- Helpers are raw pthreads, because this Miri-GenMC build crashes on a second
  `std::thread::spawn`. Leak checking is off, `zeroize` in the scrub is
  replaced by `black_box`, and GenMC does not model allocation reuse.

## Relation to the Lean proofs

[`lean-hw/Parallel/Pool.lean`](../../lean-hw/Parallel/Pool.lean),
[`PoolBorrow.lean`](../../lean-hw/Parallel/PoolBorrow.lean) and the other
`Pool*.lean` files prove the join and borrow argument over an abstract event
model under stated hypotheses about the atomics, and the
`scripts/check-pool-*.py` checks tie that model to the source (herd7 litmus
tests under RC11, Miri). Verus here
checks the same protocol against code with the real control flow, including
the spin and park branches, panic bit and overflow, but only under SC. GenMC
runs the actual source under the Rust memory model, but only in small bounded
configurations.
