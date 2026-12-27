import HarnessX86.SRecover
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignF
open Arena
variable {v : S} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}
variable {q : Input}

def changes (v : S) (sp off : Nat) :=
  (sp+v.fptr,sp+v.fptr+8) :: (sp+v.root,sp+v.root+v.n) :: full v sp off

structure Code (v : S) : Prop where
  program : Program v
  gaps : Gaps v
  far : v.n=32 → 800 ≤ v.root

theorem code16 : Code s16 := ⟨program16,gaps16,by decide⟩
theorem code24 : Code s24 := ⟨program24,gaps24,by decide⟩
theorem code32 : Code s32 := ⟨program32,gaps32,by decide⟩

/-- Algorithm 16 in slh_sign_internal followed by its actual Algorithm 17
call. The pk is reconstructed from the bytes just written, not derived
from the seeds by a second, independent tree-generation procedure. -/
theorem Code.correct (c : Code v) (pr : Verify.Profile v.v p)
    (e : Space v q.sp s.mem) (dg : Digest q p s.mem origin) (h : Locals v q p s.mem)
    (pool : Pool s.mem origin) (budget : origin+210000 ≤ limit)
    (spill : BaseB.Spill v.b (q.bits p) s.mem) (start : BaseB.Initial v.b (q.bits p) s) :
    ReachesRet image (BitVec.ofNat 64 v.ht) s fun t =>
      MemFrame s.mem t.mem (changes v q.sp origin) ∧ ∃ ptr last,
        Result v q p t ptr last ∧ origin ≤ last ∧ last ≤ origin+210000 := by
  refine chain (c.program.construct c.gaps pr e dg h pool budget spill start) ?_
  rintro t tp ⟨ft,pt,o,d,lo,hi⟩
  refine (c.program.recovered c.gaps c.far pr tp d).mono ?_
  rintro u ⟨fu,last,res,a,b⟩
  exact ⟨ft.trans fu (by simp [changes,after,full,area,localArea];intros;omega),
    pt,last,res,by omega,by omega⟩

end SignF
end HarnessX86.Process
