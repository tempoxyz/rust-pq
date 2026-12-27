import HarnessX86.SRouting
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

theorem emit (l : Layout v) (b : Routing v) (q : Append.Site) (h : q=v.secret ∨ q=v.sibling)
    (c : Append.Code q) (pc : s.rip = BitVec.ofNat 64 q.pc)
    (e : Env v z s.mem) (r : Regs v z s ptr xs.length)
    (vec : Buffer v z s.mem ptr cap off xs) (budget : z.origin+4*(xs.length+v.n) ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 q.done) s fun t =>
      MemFrame s.mem t.mem (steps v z.sp z.origin) ∧
      ∃ pt ct last, Buffer v z t.mem pt ct last (xs ++ outBytes s.mem (z.sp+q.src) v.n) ∧
        Regs v z t pt (xs.length+v.n) ∧ (∀ i, Tag v s i → Tag v t i) ∧
        (q=v.sibling → (∀ i j, Counters v z s i j → Counters v z t i j) ∧ reload v z t) := by
  have lo := e.lo
  have hi := e.hi
  have size := l.size
  have pieces : q.n=v.n ∧ q.d=v.vec ∧ q.cache=v.vec+8 ∧
      q.pr=v.secret.pr ∧ q.lr=3 ∧ q.mode≠2 ∧ q.aux=0 := by
    rcases h with rfl|rfl
    · exact ⟨l.one.1,rfl,l.one.2.1,rfl,b.lr.1,by rw [b.modes.1];decide,b.modes.2.1⟩
    · obtain ⟨n,d,a,_,_,pr⟩ := l.two
      exact ⟨n,d,a,pr,b.lr.2,b.modes.2.2⟩
  obtain ⟨w,d,addr,pr,lr,mode,aux⟩ := pieces
  have guard : Append.inputs q s z.sp ptr xs.length := by
    simp only [Append.inputs,pr,lr,aux]
    exact ⟨fun _=>r.2.2.1,fun hh=>False.elim (mode hh),fun hh=>False.elim (mode hh),
      fun _=>r.2.1,fun a=>False.elim (a rfl)⟩
  refine (c.run pc r.1 guard (by omega) (by omega) e.al (e.toReady.wr (by omega) (by omega))
    (by rw [d];exact vec : Append.Held s.mem (z.sp+q.d) z.origin 0 ptr cap off xs) (by omega)).mono ?_
  rintro t ⟨f,pt,ct,last,vv,t4,rr,rl,keep,loads⟩
  obtain ⟨k15,k13,kt,kj,kd⟩ := b.keep q h
  rw [w,d] at vv
  rw [pr] at rr
  rw [lr,w] at rl
  have tag : ∀ i, Tag v s i → Tag v t i := fun i ht a => (keep _ (kt a)).trans (ht a)
  refine ⟨f.mono ?_,pt,ct,last,vv,⟨t4,rl,rr,(keep _ k15).trans r.2.2.2.1,
    fun a => (keep _ (k13 a)).trans (r.2.2.2.2 a)⟩,tag,?_⟩
  · simp [steps,work,callArea,Append.area,d,addr];intros;omega
  · intro eq
    refine ⟨fun i j h => ⟨tag i h.1,(keep _ kj).trans h.2.1,(keep _ kd).trans h.2.2⟩,?_⟩
    intro ne
    rw [loads 9 v.md (by rw [eq];exact b.cache ne),e.book.md]

theorem reload.eq (r : reload v z s) (h : t=s) : reload v z t := h ▸ r

end SignF
end HarnessX86.Process
