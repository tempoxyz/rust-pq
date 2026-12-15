import HarnessX86.SSpace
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

structure Built (v : S) (q : Input) (p : Spec.Params) (s : State) (ptr off : Nat) : Prop where
  space : Space v q.sp s.mem
  locals : Locals v q p s.mem
  dg : Digest q p s.mem off
  pool : Pool s.mem off
  budget : off+3072 ≤ limit
  regs : Regs v (q.args p 0 0) s ptr p.forsSigBytes
  rel : reload v (q.args p 0 0) s
  bot : Arena.base ≤ ptr
  top : ptr+p.forsSigBytes ≤ Arena.base+off
  data : outBytes s.mem ptr p.forsSigBytes=q.fors p

theorem Program.construct (c : Program v) (g : Gaps v) (pr : Verify.Profile v.v p)
    (e : Space v q.sp s.mem) (dg : Digest q p s.mem origin) (h : Locals v q p s.mem)
    (pool : Pool s.mem origin) (budget : origin+210000 ≤ limit)
    (spill : BaseB.Spill v.b (q.bits p) s.mem) (start : BaseB.Initial v.b (q.bits p) s) :
    ReachesRet image (BitVec.ofNat 64 v.stop) s fun t =>
      MemFrame s.mem t.mem (full v q.sp origin) ∧
      ∃ ptr off, Built v q p t ptr off ∧ origin ≤ off ∧ off ≤ origin+205000 := by
  have lo := e.lo
  have hi := e.hi
  obtain ⟨bot,cur,edge,lim⟩ := Append.consts
  have base : 0x200000+0x27db0 ≤ Arena.base := by decide
  have kb := pr.valid.k_le
  have ka := pr.valid.k_pos
  have ab := pr.valid.a_le
  have ap := pr.valid.a_pos
  have mdlo := dg.bot
  have mdhi := dg.top
  obtain ⟨bits,_,size⟩ := pr.cut
  have top := c.len
  have avail : BaseB.Live v.b (q.bits p) s.mem q.msg origin origin := by
    refine ⟨⟨⟨⟨ap,ab⟩,⟨ka,kb⟩,bits,?_⟩,?_,spill,?_,e.wr ?_ ?_,pool.rd mdlo ?_,dg.value⟩,
      ?_,e.wr ?_ ?_,pool,Or.inl mdhi⟩ <;> (try dsimp only [Input.bits]) <;> omega
  refine bind (c.parse.correct avail (by omega) start) ?_
  rintro t tp rt ⟨⟨dp,dc,o,⟨j,b,x,r⟩,store,live,o1⟩,ft⟩
  have fa : MemFrame s.mem t.mem (full v q.sp origin) :=
    ft.mono (by simp [BaseB.area,Input.bits,full,area,localArea,S.tmp];intros;omega)
  have et := e.pass fa rt (by simp [full,area,localArea];omega)
  have ht := h.pass g c.safe lo fa
  have w := store.vec
  have sizeD : (Spec.base2b q.msg (q.bits p).a (q.bits p).k).length = p.k := BaseB.digitsLen ..
  have fit := w.fits
  obtain ⟨ll,hh,rr⟩ := w.right live.pool (by omega)
  have ol := store.reserve.lo
  have olim := live.pool.free
  have setup : Ready v (q.args p dp o) t.mem :=
    ⟨lo,hi,e.al,⟨ap,ab⟩,⟨ka,kb⟩,et.stack,et.tables,ht.book,w.values,sizeD,BaseB.digitsBound q.msg p.a p.k,
      by dsimp only [Input.args];omega,by dsimp only [Input.args];omega,
      live.pool.rd ll (by dsimp only [Input.args];omega),dg.tree,dg.kp⟩
  have r15 := r.1.spare (by rw [c.regs.1];decide)
  rw [c.regs.1] at r15
  have reg : v.n≠16 → t.regs 13 = BitVec.ofNat 64 p.a := by
    intro ne;obtain ⟨hw,qr⟩ := c.regs.2 ne
    rw [← qr];exact r.2 hw
  have small : p.forsSigBytes<50000 := by have := pr.form;have := pr.bound;omega
  refine bind (c.forest pr setup tp r.1.stack r15 reg w.pointer live.pool (by omega)) ?_
  rintro u up ru ⟨fu,rl,pt,ct,last,vv,row⟩
  have f : MemFrame s.mem u.mem (full v q.sp origin) :=
    fa.trans fu (by simp [full,area,localArea];intros;omega)
  have sz := Input.size (q:=q) v pr
  have pos : 0<p.forsSigBytes := Nat.mul_pos (Nat.mul_pos ka (by omega))
    (by rw [c.width pr];exact c.sign.layout.width.2.2.2)
  have fits0 := vv.vec.fits
  have prior := vv.vec.prior (by omega)
  have o2 := vv.start
  have o3 := vv.bound
  dsimp only [Input.args] at o2 o3
  rw [sz] at row
  refine ReachesRet.done up ⟨f,pt,last,⟨e.pass f (ru.trans rt) (by simp [full,area,localArea];omega),
    h.pass g c.safe lo f,dg.pass f (by omega) (by simp [full,area,localArea];omega),
    vv.pool,by omega,⟨row.1.1,row.1.2.1,row.1.2.2.1,row.1.2.2.2⟩,rl,prior.1,by omega,?_⟩,
    by omega,by omega⟩
  have val := vv.vec.value
  rw [sz] at val
  exact val

end SignF
end HarnessX86.Process
