import HarnessX86.MHResize
import HarnessX86.MHSink
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 1200000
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

theorem Pair.vec (e : Env q z m) (_l : Layout q) (p : Pair q z m) (pool : Pool m off)
    (past : z.start q≤off) :
    Vec m z.sp (z.buf q) (2*q.n) off z.part := by
  have h := e.size.2.1
  have sz := pool.free
  have edge := Buffer.floor
  unfold Args.start at past
  refine ⟨p.cap,p.ptr,p.len.trans h.symm,by rw [h];exact p.data,by omega,?_,?_⟩ <;>
    unfold Args.buf <;> intros <;> omega

theorem extend (h : Real q) (e : Env q z s.mem) (v : Pair q z s.mem)
    (bk : Book q z s0 s.mem) (p : Pool s.mem off) (past : z.start q≤off) (cost : off≤z.start q+1520)
    (small : Bool) (pc : s.rip=BitVec.ofNat 64 (if small then q.raw else q.back))
    (g : continued q z s small) (val0 : outBytes s.mem (z.sp+q.dig) (width q.wide)=z.inner q) :
    ReachesRet image (BitVec.ofNat 64 q.done) s fun u =>
      sinkRegs q z u (Arena.base+off) ∧ MemFrame s.mem u.mem (localArea q z) ∧
      Pool u.mem (off+q.outer) ∧ outBytes u.mem (Arena.base+off) q.outer=z.outer q := by
  have l := h.layout
  have lo := e.space.low
  have hi := e.top
  have rb := e.room
  have mx := l.high
  have mn := l.min
  have fr := l.frame
  have low := l.low
  have dg := l.dig
  have ou := l.outer
  have wi := l.width
  have rt : q.grown<2^47 := by rcases h with rfl|rfl|rfl <;> decide
  have eq : q.outer=2*q.n+width q.wide := rfl
  have a : z.origin+3*q.n≤off := past
  have free : off+q.outer≤limit := by unfold Args.start at cost;omega
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  refine chain (growth h small s z pc g v.cap bk.want bk.dst (by omega) (by omega)
    (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨tg,tr,mt⟩
  have nc : Method.reserve8.alloc (2*q.n) (2*q.n+width q.wide)=q.outer := by
    simp [Method.alloc,Method.minCap];omega
  refine chain (Scratch.reserve e.space p (v.vec e l p past) tr tp mt rt (by omega) (by omega) nc free) ?_
  rintro u up ⟨u4,gu,fu,pu,vu⟩
  have bu := (bytes_frame fu (z.sp+q.dig) (width q.wide) (by simp [Scratch.touched];omega)).trans val0
  have bu' := vu.value
  rw [e.size.2.1] at bu'
  refine (sink h u z _ up u4 (tg.pass gu) vu.pointer (vu.len.trans e.size.2.1) (by omega)
    ((fu.accessible _ _ _).trans (e.wr (by omega) (by omega))) (by omega)
    (pu.wr (by omega) (by omega))).mono ?_
  rintro w ⟨wg,mw⟩
  obtain ⟨fw,bw⟩ := Scratch.scatter_ok q.wide u.mem (Arena.base+off+2*q.n) (z.sp+q.dig)
  rw [← mw] at fw bw
  refine ⟨wg,fu.trans fw (by simp [localArea,Scratch.touched];intros;omega),
    pu.pass fw (by simp;omega) (by simp;omega),?_⟩
  rw [eq,out_join,bw,bu,bytes_frame fw _ _ (by simp),bu']
  rfl

theorem digestSeed (h : Real q) (e : Env q z s.mem) (p : Pool s.mem z.origin)
    (pc : s.rip=BitVec.ofNat 64 q.entry) (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+(q.frame-8)))
    (rg : initialRegs z s) (len0 : s.mem.readLE (z.sp+q.frame) 8=z.len) :
    ReachesRet image (BitVec.ofNat 64 q.done) s fun w =>
      MemFrame s.mem w.mem (changes q z) ∧ Book q z s w.mem ∧
      ∃ off, sinkRegs q z w (Arena.base+off) ∧ z.origin≤off ∧ off+q.outer≤z.origin+2048 ∧
        Pool w.mem (off+q.outer) ∧ outBytes w.mem (Arena.base+off) q.outer=z.outer q := by
  have l := h.layout
  have fr := l.frame
  have mx := l.high
  have ou := l.outer
  refine chain (outer h e p pc h4 rg len0) ?_
  rintro t tp ⟨t4,tg,ft,pt,bt,vt⟩
  refine chain (path h (e.pass l ft) pt tp t4 tg bt vt) ?_
  rintro u up ⟨ug,fu,bu,vu,⟨off,a,c,pu⟩,val0⟩
  have eu := (e.pass l ft).pass l fu
  have pc' : u.rip=BitVec.ofNat 64 (if decide (z.len<q.cut) then q.raw else q.back) := by simpa using up
  refine (extend h eu vu bu pu a c _ pc' ug val0).mono ?_
  rintro w ⟨wg,fw,pw,bw⟩
  unfold Args.start at a c
  exact ⟨(ft.trans fu (rs'':=changes q z) (fun _ _ o => ⟨o,o⟩)).trans fw
    (by simp [localArea,changes];intros;omega),bu.pass l eu fw,off,wg,by omega,by omega,pw,bw⟩


end Sha.Message
end HarnessX86.Process
