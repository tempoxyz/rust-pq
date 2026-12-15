import HarnessX86.SBuild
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

def pushed (v : S) (sp : Nat) := [(sp-40,sp),(sp+v.fptr,sp+v.fptr+8)]

def after (v : S) (sp off : Nat) :=
  (sp+v.fptr,sp+v.fptr+8) :: (sp+v.root,sp+v.root+v.n) :: (sp-4096,sp) :: [(Arena.base+off,cursor+8)]

theorem callFacts (c : Program v) (pr : Verify.Profile v.v p) (d : Built v q p s ptr off)
    (sp : t.regs 4 = BitVec.ofNat 64 (q.sp-40)) (out : t.regs 7 = BitVec.ofNat 64 (q.sp+v.root))
    (a : t.regs 6 = BitVec.ofNat 64 p.a) (k : t.regs 2 = BitVec.ofNat 64 p.k)
    (sig : t.regs 1 = BitVec.ofNat 64 ptr) (size : t.regs 8 = BitVec.ofNat 64 p.forsSigBytes)
    (md : t.regs 9 = BitVec.ofNat 64 q.md) (mt : t.mem=callM v q.sp ptr p.mdBytes s.mem) :
    MemFrame s.mem t.mem (pushed v q.sp) ∧ Forest.In v.v.f (q.recover v p ptr) t ∧
    t.mem.readLE ((q.recover v p ptr).sp+v.v.f.frame-8) 8 = v.ht ∧
    (v.n=32 → t.mem.readLE (q.sp+v.fptr) 8=ptr) := by
  have lo := d.space.lo
  have hi := d.space.hi
  have sz := c.dims.room.2
  have slots := c.sign.layout.slots
  have ad := c.above
  have bytes := pr.cut.2.2
  have pt := d.top
  have lim := d.pool.free
  have := Append.consts
  have frame : (q.recover v p ptr).sp+v.v.f.frame=q.sp-32 := Nat.sub_add_cancel (by omega)
  refine ⟨?_,⟨by rw [frame,Nat.sub_sub];exact sp,out,a,k,sig,size,md,?_,?_,?_⟩,?_,?_⟩
  · rw [mt];unfold callM
    repeat apply memFrame_write_in _ _ _ _ (by simp [pushed];intros;omega)
    split
    · rename_i eq
      apply memFrame_write_in _ _ _ _ (by simp [pushed,S.fptr,eq] <;> intros <;> omega)
      exact MemFrame.refl _ _
    · exact MemFrame.refl _ _
  all_goals
    try rw [frame]
    try dsimp only [Input.recover]
    rw [mt]
    try rw [show q.sp-32+8=q.sp-24 by omega]
    try rw [show q.sp-32+16=q.sp-16 by omega]
    try rw [show q.sp-32-8=q.sp-40 by omega]
    unfold callM
    try
      intro eq
      unfold S.fptr
      rw [ite_eq_left eq,ite_eq_left eq]
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals omega

theorem Built.inputs (d : Built v q p s ptr off) (c : Program v) (g : Gaps v)
    (pr : Verify.Profile v.v p) (f : MemFrame s.mem t.mem (pushed v q.sp))
    (rt : t.mem.regions=s.mem.regions) :
    Forest.Inputs v.v.f (q.recover v p ptr) t.mem off := by
  have lo := d.space.lo
  have hi := d.space.hi
  have al := d.space.al
  have := c.dims.room.2
  have := c.dims.aligned.2
  have width := c.dims.n.trans c.sign.layout.width.1
  have w := c.width pr
  have := c.sign.layout.width
  have := c.sign.layout.slots
  have := c.sign.layout.size
  have := c.above
  have := d.bot
  have := d.top
  obtain ⟨bot,cr,edge,lim⟩ := Append.consts
  have pool := d.pool.pass f (by simp [pushed];omega) (by simp [pushed];omega)
  have e := d.space.pass f rt (by simp [pushed];omega)
  have := pool.free
  have := d.dg.bot
  have := d.dg.top
  have := pr.form
  have := pr.bound
  obtain ⟨bits,_,sm⟩ := pr.cut
  have tot : v.v.f.total (q.recover v p ptr) ≤ p.forsSigBytes := by
    change p.k*(p.a+1)*v.v.f.n ≤ p.k*(1+p.a)*p.n
    rw [width,w,Nat.add_comm p.a 1];exact Nat.le_refl _
  have point : Forest.Point (q.recover v p ptr) t.mem := by
    have pt := d.locals.point.pass f (g.saved q.sp).1
    exact ⟨pt.tree,pt.layer,pt.typ,pt.kp⟩
  have fs : Forest.Space v.v.f (q.recover v p ptr) t.mem := by
    refine ⟨?_,?_,?_,e.wr ?_ ?_,e.tables,?_,?_,e.rd ?_ ?_,?_,?_,pool.rd ?_ ?_,tot,
      ⟨pr.valid.a_pos,pr.valid.a_le⟩,⟨pr.valid.k_pos,pr.valid.k_le⟩,?_,d.dg.tree,d.dg.kp⟩ <;>
      (try dsimp only [Input.recover]) <;> omega
  refine ⟨fs,pool,d.budget,?_,?_,e.wr ?_ ?_,?_,?_,e.rd ?_ ?_,point,?_,?_,?_,bits,sm,?_,
    pool.rd ?_ ?_,?_⟩ <;> (try dsimp only [Input.recover,S.root]) <;> omega

end SignF
end HarnessX86.Process
