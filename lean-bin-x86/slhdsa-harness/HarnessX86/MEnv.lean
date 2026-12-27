import HarnessX86.MConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignTree
open Arena
open SignChain (Args)
variable {w : M} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len hp : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

theorem Env.pass (e : Env w z m hp pk sk) (l : Layout w)
    (f : MemFrame m m1 (area w z.sp origin)) (rt : m1.regions=m.regions) : Env w z m1 hp pk sk := by
  have lo := e.space.lo
  have : 0x200000+0x27db0 ≤ Arena.base := by decide
  have := Append.consts
  obtain ⟨a,b,c,d,h,_⟩ := l.slots z.sp origin lo
  exact ⟨e.space.pass f rt (by simp [area,childArea];omega),
    ⟨(bytes_frame f _ _ b).trans e.book.pk,(bytes_frame f _ _ a).trans e.book.sk,
      (f.readLE _ _ c).trans e.book.layer,(f.readLE _ _ d).trans e.book.leaf,
      (f.readLE _ _ h).trans e.book.hg⟩,e.tree,e.layer,e.kp,e.height⟩

theorem small (f : MemFrame m m1 (childArea w sp)) : MemFrame m m1 (area w sp origin) :=
  f.mono (by simp [area])

theorem Env.fits (e : Env w z m hp pk sk) (hj : j<hp) : X.fits (SignF.sib z.kp j) j := by
  have step : SignF.sib z.kp j+1 ≤ 2^(hp-j) := SignF.sibBound e.kp hj
  unfold X.fits
  refine Nat.le_trans (Nat.mul_le_mul_right _ step) ?_
  rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_trans e.height.2 (by decide))

theorem Env.ready (e : Env w z m hp pk sk) (l : Layout w) (a : SignChain.LayoutW w.c)
    (c : SignChain.Layout w.c) (x : X.Layout w.x) (hj : j<hp) : X.Env w.x (node w z) j m := by
  have := e.height
  have := e.space.lo
  have hi := e.space.hi
  change z.sp+w.c.v.save ≤ _ at hi
  have := e.space.al
  have sizes := l.sizes
  dsimp only [M.v] at sizes
  have := l.width
  have := a.main.slots
  have ww : w.c.v.n=w.n := c.width.1.symm
  have := x.mod16
  have fr : w.x.frame=112+2*w.x.n := rfl
  have : 0x240000 ≤ bssEnd := by decide
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,e.layer,e.tree,e.space.wr ?_ ?_,e.space.wr ?_ ?_,
    e.space.rd ?_ ?_,e.space.rd ?_ ?_,e.space.tables⟩ <;> dsimp only [node,M.v,X.room] <;> omega

abbrev Held (w : M) (z : Args) (m : Memory) (origin ptr cap off : Nat) (xs : Bytes) :=
  Append.Held m (z.sp+w.q.d) origin 0 ptr cap off xs

theorem transfer (l : Layout w) (b : Held w z m origin ptr cap off xs) (lo : bssEnd+4096 ≤ z.sp)
    (f : MemFrame m m1 (childArea w z.sp)) : Held w z m1 origin ptr cap off xs := by
  have := Append.consts
  refine b.pass f (l.slots _ origin lo).2.2.2.2.2 ?_
    (b.pool.pass f (by simp [childArea];omega) (by simp [childArea];omega))
  intro h
  have := b.vec.fits
  have := b.vec.right b.pool h
  simp [childArea];omega

theorem Regs.pass (q : Regs w z s j len) (l : Layout w) (k : saved s t)
    (t4 : t.regs 4=BitVec.ofNat 64 z.sp) : Regs w z t j len :=
  let b := l.regs _ _ k
  ⟨⟨t4,b.1.trans q.1.2.1,k.r15.trans q.1.2.2⟩,b.2.1.trans q.2.1,b.2.2.trans q.2.2⟩

def point (z : Args) (p : Spec.Params) (pk sk : Bytes) (j : Nat) :=
  Spec.xmssNode p sk (SignF.sib z.kp j) j pk (ad z)

theorem blockStep : block z p md sk pk (j+1) = block z p md sk pk j ++ point z p pk sk j := by
  simp [block,auth,List.range_succ,point,List.append_assoc]

end SignTree
end HarnessX86.Process
