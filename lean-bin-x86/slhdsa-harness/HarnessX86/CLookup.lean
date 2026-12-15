import HarnessX86.CPrf
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}
variable {ds : List Nat}

theorem logFacts (l : LayoutW r) (i0 : i<256) (dl : d<16) (hm : m1=logM r m sp i d) :
    MemFrame m m1 (logArea r sp) ∧ m1.readLE (sp+r.stamp) 4=i ∧ m1.readLE (sp+r.spill) 8=i ∧
    m1.readLE (sp+r.turns) 4=d := by
  obtain ⟨_,_,_,_,_,_,a,b⟩ := l.ranges sp
  simp at a b
  rw [hm];unfold logM
  refine ⟨?_,?_,?_,?_⟩
  · repeat apply memFrame_write_in _ _ _ _ (by simp [logArea] <;> intros <;> omega)
    exact MemFrame.refl _ _
  all_goals
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals omega

theorem Pre.eval (c : Pre r) (fam : p.family=.shake) (w : p.n=r.n)
    (e : Env r z s.mem origin dp ds pk sk) (pc : s.rip=BitVec.ofNat 64 r.branch)
    (r0 : fixed r z s) (il : i<256) (nz : 0<d) (bd : d<16)
    (idx : s.mem.readLE (z.sp+r.stamp) 4=i) (h : s.mem.readLE (z.sp+r.turns) 4=d)
    (x0 : outBytes s.mem (z.sp+r.x) r.n=xs) :
    ReachesRet image (BitVec.ofNat 64 r.done) s fun t =>
      kept s t ∧ fixed r z t ∧ MemFrame s.mem t.mem (work r z.sp) ∧
      outBytes t.mem (z.sp+r.x) r.n = value p z xs pk i d := by
  refine Process.chain (c.spin s z.sp i pc r0.1 il e.space.hi (e.space.wr (by omega) (by omega)) idx) ?_
  rintro t tp ⟨t4,kt,ka,ir,jr,mt⟩
  have mem : SignF.Space r.v z.sp t.mem := mt ▸ e.space
  have fld : Fields r z t.mem d := by rw [mt];exact ⟨e.book.layer,e.book.tree,e.book.node,h⟩
  refine (c.chain.run (j:=0) fam w il bd e.tree (d-1) mem ⟨t4,ka.trans r0.2,ir,jr⟩ tp fld
    (by rw [mt];exact e.book.pk) (by rw [mt];exact x0 : outBytes t.mem (z.sp+r.x) r.n=value p z xs pk i 0)
    (by omega)).mono ?_
  rintro u ⟨ku,cu,fu,vu⟩
  rw [mt] at fu
  exact ⟨kt.trans ku,⟨cu.stack,cu.ar⟩,fu,vu⟩

theorem Pre.walk (c : Pre r) (fam : p.family=.shake) (w : p.n=r.n)
    (e : Env r z s.mem origin dp ds pk sk)
    (pc : s.rip=BitVec.ofNat 64 (if d=0 then r.done else r.branch))
    (r0 : fixed r z s) (il : i<256) (bd : d<16)
    (idx : s.mem.readLE (z.sp+r.stamp) 4=i) (h : s.mem.readLE (z.sp+r.turns) 4=d)
    (x0 : outBytes s.mem (z.sp+r.x) r.n=xs) :
    ReachesRet image (BitVec.ofNat 64 r.done) s fun t =>
      kept s t ∧ fixed r z t ∧ MemFrame s.mem t.mem (work r z.sp) ∧
      outBytes t.mem (z.sp+r.x) r.n = value p z xs pk i d := by
  split at pc
  · rename_i hz;rw [hz];exact ReachesRet.done pc ⟨⟨rfl,rfl⟩,r0,MemFrame.refl _ _,x0⟩
  · exact c.eval fam w e pc r0 il (by omega) bd idx h x0

end SignChain
end HarnessX86.Process
