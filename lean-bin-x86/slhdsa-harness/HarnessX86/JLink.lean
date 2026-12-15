import HarnessX86.JBridge
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignHT
open Arena
open SignChain (Args)
variable {v : H} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L x y len hp credit first last size basePtr : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}
variable {out src n : Nat}
open Serialize (J)
variable {j0 : J} {q : SignF.Input} {caller : State} {ra : Nat}

def Protected (v : H) : Prop :=
  ∀ sp origin, bssEnd+4096≤sp →
    let rs := SignF.changes v.s sp origin
    Outside (sp+v.s.hp) 8 rs ∧ Outside (sp+v.s.shift) 8 rs ∧ Outside (sp+v.mask) 8 rs ∧
    Outside (sp+v.s.out) 8 rs ∧ Outside (sp+v.s.pk) v.n rs ∧ Outside (sp+v.s.sk) v.n rs ∧
    Outside (sp+v.s.r) v.n rs ∧ ∀ a n, Outside a n (used v sp origin) → Outside a n rs

macro "js_protected" : tactic => `(tactic| (
  intro sp origin lo
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intros; simp [H.s,H.c,H.mask,used,SignF.changes,SignF.full,SignF.area,SignF.localArea,SignF.S.vec,
    SignF.S.dest,SignF.S.tmp,SignF.S.fptr,SignF.S.root] at * <;> (have := Append.consts.2.2.1;omega)))

theorem safe16 : Protected h16 := by js_protected
theorem safe24 : Protected h24 := by js_protected
theorem safe32 : Protected h32 := by js_protected

structure Body (v : H) : Prop where
  forest : SignF.Code v.s
  tail : Tail v
  final : ∃ j i, Join v j i
  safe : Protected v

theorem body16 : Body h16 := ⟨SignF.code16,tail16,⟨_,_,join16⟩,safe16⟩
theorem body24 : Body h24 := ⟨SignF.code24,tail24,⟨_,_,join24⟩,safe24⟩
theorem body32 : Body h32 := ⟨SignF.code32,tail32,⟨_,_,join32⟩,safe32⟩

theorem Body.later (b : Body v) (pr : Verify.Profile v.s.v p)
    (tr : Trailer v q.sp q.out ra caller s.mem)
    (e : BeforeHT v q.sp q.out p q.pk q.sk s.mem) (par : Verify.Params s.mem q.par p)
    (pc : s.rip=BitVec.ofNat 64 v.s.ht) (res : SignF.Result v.s q p s src origin)
    (tree : q.tree<2^64) (kp : q.kp<2^p.hp) (budget : origin+760000≤limit)
    (r : outBytes s.mem (q.sp+v.s.r) v.n=xs) :
    ReachesRet image (BitVec.ofNat 64 ra) s fun t =>
      t.regs 4=BitVec.ofNat 64 (q.sp+v.s.frame) ∧ saved caller t ∧
      MemFrame s.mem t.mem (writesTo v q.sp q.out origin) ∧ Output t.mem q.out (assembled q p xs) := by
  have l := b.tail.proof.toCode
  obtain ⟨j,i,joiner⟩ := b.final
  have lo := tr.lo
  have := res.top
  have := res.pool.free
  have := Append.consts
  refine chain (b.tail.correct pr e par pc res tree kp (by omega)) ?_
  rintro t tp ⟨g,h⟩
  have ft := outside l b.tail.setup g
  obtain ⟨a,d⟩ := span l b.tail.setup lo g
  have val := (bytes_frame ft _ _ (by simp;omega : Outside src p.forsSigBytes _)).trans res.bytes
  refine (joiner.run l pr (tr.pass ft) tp h val res.top res.start
    (a.trans e.output) (d.trans r) budget).mono ?_
  rintro u ⟨u4,k,fu,out⟩
  exact ⟨u4,k,ft.trans fu (by simp [writesTo,used];intros;omega),out⟩

end SignHT
end HarnessX86.Process
