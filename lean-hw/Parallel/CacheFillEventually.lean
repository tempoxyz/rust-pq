import Parallel.Eventually
import Parallel.CachePoolJoin

/-! The cache-fill callbacks under every schedule, as one judgment. -/

open Aeneas Aeneas.Std Result Aeneas.Data.Coinductive
namespace CacheopsRust.cache.parallelSign.CachePoolHeap
open ParallelCached.Tickets ParallelWorkerInterleave
open slhdsa.ParallelKeygenHost (PoolOutcome participants)

variable {N : Usize}

namespace Replay

/-- Whichever worker runs next at each step, workers satisfying the
per-instruction equations all return, with a heap accepted by the pool's
return witness. There is no trace, fairness or normal-return premise. -/
theorem every_schedule_returns (jobs : TypedPlan N) (run : Writes N → Worker N)
    (localSteps : EachInstruction jobs run) (pool : PoolOutcome) (limit : Nat)
    (owns : (jobs.flatten.map Prod.fst).Nodup)
    (capacity : jobs.length+participants pool limit<Usize.max) :
    Eventually (fun c : Configuration N =>
        ParallelWorkerPool.Returned pool limit (run []) start c.1 ∧
          c.2=List.replicate (participants pool limit) (pure ()))
      (start,List.replicate (participants pool limit) (run [])) := by
  apply Eventually.of_fair
  intro trace starts fair
  obtain ⟨t,returned,threads,_⟩ :=
    fair_return jobs run localSteps pool limit owns capacity trace starts ⟨fair.1,fair.2⟩
  exact ⟨t,returned,threads⟩

/-- The same judgment with the signer's queue model as the postcondition:
every ticket was issued, no worker is live, and the final heap is one the
model reaches and cannot leave. -/
theorem every_schedule_joins (jobs : TypedPlan N) (run : Writes N → Worker N)
    (localSteps : EachInstruction jobs run) (pool : PoolOutcome) (limit : Nat)
    (owns : (jobs.flatten.map Prod.fst).Nodup)
    (capacity : jobs.length+participants pool limit<Usize.max) :
    Eventually (fun c : Configuration N =>
        c.2=List.replicate (participants pool limit) (pure ()) ∧
          Reach jobs (participants pool limit) ⟨jobs.length,c.1.counter,[],c.1.cells⟩ ∧
          ¬∃ next, ParallelCached.Tickets.Step jobs ⟨jobs.length,c.1.counter,[],c.1.cells⟩ next)
      (start,List.replicate (participants pool limit) (run [])) := by
  refine (every_schedule_returns jobs run localSteps pool limit owns capacity).mono ?_
  rintro ⟨heap,threads⟩ ⟨returned,done⟩
  have live : 0<participants pool limit := by unfold participants; split <;> omega
  obtain ⟨out,ran,normal⟩ := returned.callbacks
  have model := normal_return jobs run localSteps _ owns capacity heap out normal ran
  exact ⟨done,terminal_of_callbacks jobs _ live owns heap out model normal⟩

end Replay
end CacheopsRust.cache.parallelSign.CachePoolHeap
