import HarnessX86.TReserve
import HarnessX86.TCommit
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

theorem reg.pass (r : reg v s sp T j size) (l : Layout v) (k : saved s t)
    (h : t.regs 4=BitVec.ofNat 64 x) : reg v t x T j size :=
  let d := l.regs _ _ k
  ⟨h,k.r15.trans r.2.1,d.2.2.1.trans r.2.2.1,d.2.1.trans r.2.2.2⟩

theorem pair.pass (r : pair v z s ptr size) (l : Layout v) (k : saved s t)
    (h : t.regs 4=BitVec.ofNat 64 z.sp) : pair v z t ptr size :=
  let d := l.regs _ _ k
  ⟨r.1.pass l k h,d.1.trans r.2.1,d.2.2.2.trans r.2.2⟩

structure Concat (v : H) : Prop extends Reserve v where
  append : Move v
  store : Commit v

theorem concat16 : Concat h16 := ⟨reserve16,move16,commit16⟩
theorem concat24 : Concat h24 := ⟨reserve24,move24,commit24⟩
theorem concat32 : Concat h32 := ⟨reserve32,move32,commit32⟩

variable {src n : Nat}
def pushed (sp : Nat) := [(sp-8,sp)]

theorem Concat.copy (c : Concat v) (pc : s.rip=BitVec.ofNat 64 v.move)
    (r : pair v z s src n) (old : s.regs v.old=BitVec.ofNat 64 xs.length)
    (e : SignF.Space v.s z.sp s.mem)
    (b : Append.Pending s.mem (z.sp+v.vec) origin credit ptr cap off xs n)
    (cache : s.mem.readLE (z.sp+v.cache) 8=ptr)
    (size0 : 8≤n) (bot : Arena.base≤src) (top : src+n≤cursor) (away : free ptr cap src n) :
    ReachesRet image (BitVec.ofNat 64 v.advance) s fun t =>
      reg v t z.sp z.tree (z.layer+1) n ∧ t.regs 3=s.regs 3 ∧ t.regs v.c.ar=s.regs v.c.ar ∧
      t.regs v.old=BitVec.ofNat 64 (xs.length+n) ∧ MemFrame s.mem t.mem (growArea v z.sp origin) ∧
      Held v z.sp origin credit ptr cap off t.mem (xs++outBytes s.mem src n) ∧ Cached v z.sp ptr t.mem := by
  have l := c.layout
  have lo := e.lo
  have hi := e.hi
  obtain ⟨got,eq,edge,bl⟩ := Append.consts
  have fit := b.fits
  obtain ⟨first,_,last⟩ := b.vec.right b.pool (by omega)
  have ret := l.ret.2.1
  unfold free at away
  refine chain (c.append s z.sp z.tree (z.layer+1) n src xs.length ptr pc r.1 r.2.1 old (by omega) hi
    b.pool.got (e.wr (by omega) (by omega)) cache) ?_
  rintro t tp ⟨r1,t3,ta,ts,t7,t6,t2,mt⟩
  have ft : MemFrame s.mem t.mem (pushed z.sp) := by
    rw [mt];exact (memFrame_writeLE' ..).mono (by simp [pushed];intros;omega)
  have pt := b.pool.pass ft (by simp [pushed] <;> omega) (by simp [pushed] <;> omega)
  have vt := b.pass ft (by simp [pushed] <;> omega) (by simp [pushed] <;> omega) pt
  refine chain (memcpy t tp (ptr+xs.length) src n (z.sp-8) v.copied t7 t6 t2 r1.1 (by omega)
    (by omega) (by omega) (pt.wr (by omega) (by omega)) (pt.rd bot (by omega)) (by omega)
    (by omega) ret (by rw [mt,readLE_writeLE_self];omega)
    (by rw [ft.accessible];exact e.rd (by omega) (by omega))) ?_
  rintro u up ⟨_,u4,sv,mu⟩
  rw [Nat.sub_add_cancel (by omega)] at u4
  refine (c.store u z.sp z.tree (z.layer+1) n xs.length up (r1.pass l sv u4)
    ((l.regs _ _ sv).1.trans ts) (by omega) hi
    (by rw [mu];change t.mem.accessible _ _ _ = _;rw [ft.accessible];exact e.wr (by omega) (by omega))).mono ?_
  rintro a ⟨r2,a3,ar,old',ma⟩
  rw [mu] at ma
  obtain ⟨stored,fa⟩ := Append.commit (a:=src) vt (by omega) (by omega) ma
  rw [bytes_frame ft _ _ (by simp [pushed] <;> omega)] at stored
  refine ⟨r2,(a3.trans sv.r3).trans t3,(ar.trans (l.regs _ _ sv).2.2.2).trans ta,old',
    ft.trans fa (by simp [pushed,growArea,Append.changes];intros;omega),stored,?_⟩
  intro n32
  have := l.cache n32
  rw [fa.readLE _ _ (by simp [Append.changes];omega),ft.readLE _ _ (by simp [pushed] <;> omega),cache]

theorem Concat.run (c : Concat v) (pc : s.rip=BitVec.ofNat 64 v.test)
    (r : prior v z s src n xs.length) (e : SignF.Space v.s z.sp s.mem)
    (b : Held v z.sp origin credit ptr cap off s.mem xs) (cache : Cached v z.sp ptr s.mem)
    (size0 : 8≤n ∧ n≤2432) (bot : Arena.base≤src) (top : src+n≤Arena.base+off)
    (away : 0<cap → ptr+cap≤src) (budget : origin+credit+4*(xs.length+n)≤limit) :
    ReachesRet image (BitVec.ofNat 64 v.advance) s fun t =>
      reg v t z.sp z.tree (z.layer+1) n ∧ t.regs 3=s.regs 3 ∧ t.regs v.c.ar=s.regs v.c.ar ∧
      t.regs v.old=BitVec.ofNat 64 (xs.length+n) ∧ MemFrame s.mem t.mem (growArea v z.sp origin) ∧
      ∃ pt ct last, Held v z.sp origin credit pt ct last t.mem (xs++outBytes s.mem src n) ∧
        Cached v z.sp pt t.mem := by
  have l := c.layout
  have lo := e.lo
  obtain ⟨_,eq,edge,_⟩ := Append.consts
  have ro : 0x200000+0x27db0 ≤ Arena.base := by decide
  have := b.start
  have := b.pool.free
  refine bind (c.toReserve.run pc r.1.1.1 r.1.1.2.2.2 r.2 e b cache size0 top away budget) ?_
  rintro t tp rt ⟨sv,t4,to0,ft,pt,ct,o,p,cp,sep⟩
  have et := e.pass ft rt (by simp [growArea];omega)
  refine (c.copy tp (r.1.pass l sv t4) to0 et p cp size0.1 bot (by omega) sep).mono ?_
  rintro u ⟨r2,u3,ua,old,fu,h,q⟩
  rw [bytes_frame ft _ _ (by simp [growArea];omega)] at h
  exact ⟨r2,u3.trans sv.r3,ua.trans (l.regs _ _ sv).2.2.2,old,
    ft.trans fu (by simp [growArea];intros;omega),pt,ct,o,h,q⟩

end SignHT
end HarnessX86.Process
