import HarnessX86.SRoot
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

structure Result (v : S) (q : Input) (p : Spec.Params) (s : State) (ptr off : Nat) : Prop where
  stack : s.regs 4 = BitVec.ofNat 64 (q.sp-32)
  regs : resume v s q.tree q.kp q.par ptr p.forsSigBytes q.out
  spill : v.n=32 → s.mem.readLE (q.sp+v.fptr) 8=ptr
  pool : Pool s.mem off
  start : Arena.base ≤ ptr
  top : ptr+p.forsSigBytes ≤ Arena.base+off
  bytes : outBytes s.mem ptr p.forsSigBytes = q.fors p
  key : outBytes s.mem (q.sp+v.root) v.n = q.root p

theorem resume.pass (h : resume v s T L x ptr len y) (sv : saved s t) :
    resume v t T L x ptr len y := by
  obtain ⟨ht,hl,hp,hn,ho⟩ := h
  refine ⟨sv.r15.trans ht,?_,sv.r12.trans hp,sv.r3.trans hn,sv.r5.trans ho⟩
  refine Eq.trans ?_ hl
  unfold S.leafReg
  split
  · exact sv.r13
  · exact sv.r14

theorem Program.recovered (c : Program v) (g : Gaps v) (far : v.n=32 → 800 ≤ v.root) (pr : Verify.Profile v.v p)
    (pc : s.rip = BitVec.ofNat 64 v.stop) (d : Built v q p s ptr off) :
    ReachesRet image (BitVec.ofNat 64 v.ht) s fun t =>
      MemFrame s.mem t.mem (after v q.sp off) ∧
      ∃ last, Result v q p t ptr last ∧ off ≤ last ∧ last ≤ off+1536 := by
  have e := d.space
  have h := d.locals
  have lo := e.lo
  have hi := e.hi
  have := d.top
  have := d.pool.free
  have := Append.consts
  have w := c.dims.n.trans c.sign.layout.width.1
  refine bind (c.call (q.args p 0 0) s q.par ptr p.forsSigBytes q.out p.mdBytes pc d.regs d.rel
    (by dsimp only [Input.args];omega) hi pr.valid.a_le (by omega) pr.cut.2.2
    (e.wr (by dsimp only [Input.args];omega) (by dsimp only [Input.args];omega))
    h.par h.kp h.out h.data.md h.data.a h.data.k h.len) ?_
  rintro t tp rt ⟨t4,t7,t6,t2,t1,t8,t9,kr,mt⟩
  obtain ⟨f,ins,ra,cache⟩ := callFacts c pr d t4 t7 t6 t2 t1 t8 t9 mt
  have valid : Forest.Profile v.v.f p (q.recover v p ptr) :=
    ⟨pr.family,pr.width.trans c.dims.n.symm,rfl,rfl⟩
  refine (c.trees.correct (d.inputs c g pr f rt) tp ins valid pr.pos.1 pr.pos.2
    v.ht ra c.above.2.2).mono ?_
  rintro u ⟨u4,sv,fu,⟨o,ol,oh,po⟩,root⟩
  have := c.dims.room.2
  have sub : (q.recover v p ptr).sp+v.v.f.frame=q.sp-32 := Nat.sub_add_cancel (by omega)
  rw [sub] at u4
  dsimp only [Input.recover] at fu
  have mm : MemFrame s.mem u.mem (after v q.sp off) :=
    f.trans fu (by simp [pushed,after,Forest.changed,Forest.stack,w];intros;omega)
  have := d.dg.top
  have := d.bot
  have := c.sign.layout.width
  have := c.sign.layout.size
  have := c.above
  have tdata : outBytes t.mem ptr p.forsSigBytes = q.fors p :=
    (bytes_frame f _ _ (by simp [pushed];omega)).trans d.data
  have pk : outBytes t.mem (q.sp+v.pk) v.n=q.pk :=
    (bytes_frame f _ _ (g.saved q.sp).2).trans h.data.pk
  have msg : outBytes t.mem q.md p.mdBytes=q.msg :=
    (bytes_frame f _ _ (by simp [pushed];omega)).trans d.dg.value
  refine ⟨mm,o,⟨u4,kr.pass sv,?_,po,d.bot,by omega,?_,?_⟩,ol,oh⟩
  · intro eq
    have ar := far eq
    exact (fu.readLE _ _ (by simp [Forest.changed,Forest.stack,S.fptr,eq];omega)).trans (cache eq)
  · exact (bytes_frame mm _ _ (by simp [after];omega)).trans d.data
  · dsimp only [Input.recover,Forest.Args.address] at root
    rw [w,tdata,pk,msg] at root
    exact root

end SignF
end HarnessX86.Process
