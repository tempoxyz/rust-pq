import HarnessX86.MHRoot
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 950000
set_option maxRecDepth 16000

namespace Sha.Message
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (width sha)
variable {seed want pos len0 last0 cap0 : Nat} {r root : Bytes}
variable {q : Config} {z : Args} {inner : Bool}

variable {s0 : State}

theorem holding.pass (r : holding q z s) (g : saved s t) : holding q z t :=
  ⟨r.1.pass g,fun h => g.r14.trans (r.2 h)⟩

theorem sub (f : MemFrame m m1 (inside q z)) : MemFrame m m1 (localArea q z) :=
  f.mono (by simp [localArea,inside,Args.start];intros;omega)

def Args.triple (z : Args) := z.part++z.root

theorem tripleLength (e : Env q z m) : z.triple.length=3*q.n := by
  rw [Args.triple,List.length_append,e.size.2.1,e.root.length];omega

theorem gather (h : Real q) (e : Env q z s.mem) (p : Pool s.mem (z.start q))
    (pc : s.rip=BitVec.ofNat 64 q.short) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : armed q z true s) (b : Book q z s0 s.mem) (less : z.len<q.cut) :
    ReachesRet image (BitVec.ofNat 64 q.cp) s fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ holding q z u ∧ MemFrame s.mem u.mem (inside q z) ∧
      ∃ ptr off, loaded q u ptr ∧ z.start q≤off ∧ off≤z.start q+480 ∧
        Arena.base+z.start q≤ptr ∧ ptr+3*q.n+z.len≤Arena.base+off ∧
        Pool u.mem off ∧ outBytes u.mem ptr (3*q.n)=z.triple := by
  have l := h.layout
  have lo := e.space.low
  have hi := e.top
  have rb := e.room
  have mn := l.min
  have mx := l.high
  have fr := l.frame
  have dims := l.dig
  have bound : z.start q+15*q.n≤limit := by unfold Args.start;omega
  have ap := e.root.apart
  have pos := e.len.1
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  refine chain (shortPair h e p pc h4 r) ?_
  rintro t tp ⟨t4,tg,f,pt,vt⟩
  have et := e.next l f
  have bt := b.pass l e (sub f)
  refine chain (rootStep h t z _ tp t4 tg vt.head vt.pointer (vt.len.trans e.size.2.1)
    bt.root bt.dst (by omega) (by omega) (et.wr (by omega) (by omega)) et.root.hi et.root.read
    (by omega) (pt.wr (by omega) (by omega)) (by unfold Args.start;omega) pos less) ?_
  rintro u up ⟨ug,mu⟩
  obtain ⟨fu,pu,vu⟩ := insert_ok h et pt vt e.size.2.1 et.root (by omega) (by omega) (by omega)
  have fu' : MemFrame s.mem (rCopy q z t.mem (Arena.base+(z.start q+3*q.n))) (inside q z) :=
    f.trans fu (by simp [inside];intros;omega)
  have lh := tripleLength e
  by_cases fits : z.len≤q.n
  · rw [ite_eq_left fits] at up mu
    obtain ⟨u4,ul,mu⟩ := mu
    have val0 := vu.value
    rw [show (z.part++z.root).length=3*q.n from lh] at val0
    refine ReachesRet.done up ?_
    rw [mu]
    exact ⟨u4,ug,fu',_,_,ul,by omega,by omega,by omega,by omega,pu,val0⟩
  rw [ite_eq_right fits] at up mu
  obtain ⟨req,mu⟩ := mu
  have eq : q=c24 := by rcases h with rfl|rfl|rfl <;> simp [c16,c32] at fits less ⊢ <;> omega
  subst q
  let a := {t with mem:=rCopy c24 z t.mem (Arena.base+(z.start c24+3*c24.n))}
  have ea := e.next l fu'
  have nc : Method.reserve8.alloc (4*c24.n) (3*c24.n+z.len)=8*c24.n := by
    simp [Method.alloc,Method.minCap,c24] at less ⊢;omega
  have sz : z.start c24+7*c24.n+8*c24.n≤limit := by omega
  refine chain (Scratch.reserve (s:=a) ea.space pu vu req up mu (by decide) (by omega) (by omega) nc sz) ?_
  rintro w wp ⟨w4,gw,fw,pw,vw⟩
  have fk := fu'.trans fw (rs'':=inside c24 z) (by simp [inside,Scratch.touched];intros;omega)
  have ew := e.next l fk
  have vlen : (z.part++z.root).length=72 := lh
  refine (reload w z _ wp w4 (ug.pass gw) vw.pointer (vw.len.trans vlen) (by have := ew.top;simp [c24] at this;omega)
    (ew.wr (by omega) (by simp [c24]))).mono ?_
  rintro y ⟨y4,yg,yl,my⟩
  have val0 := vw.value
  rw [vlen] at val0
  rw [my]
  refine ⟨y4,yg,fk,_,_,yl,?_,?_,?_,?_,pw,val0⟩ <;> simp [c24] at less ⊢ <;> omega


end Sha.Message
end HarnessX86.Process
