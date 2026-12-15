import HarnessX86.SPos
import HarnessX86.SLaunch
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

theorem childEnv (l : Layout v) (g : Node.Layout v.node) (e : Env v z m) (jle : j<14) :
    Node.Env v.node (z.sub v) j m := by
  have low := e.lo
  have high := e.hi
  have al := e.al
  have minimum : 0x230000 ≤ bssEnd := by decide
  have := g.frame
  have := l.width
  have := l.slots
  simp only [Args.sub]
  refine ⟨?_,?_,?_,?_,?_,e.toReady.wr ?_ ?_,e.toReady.wr ?_ ?_,?_,?_,e.toReady.rd ?_ ?_,
    ?_,?_,e.toReady.rd ?_ ?_,?_,?_,e.toReady.rd ?_ ?_,e.book.t,e.book.kind,e.book.kp,e.tables⟩ <;>
    (try simp only [Node.room]) <;> omega

theorem child (l : Layout v) (b : Routing v) (idx : Position v) (launch : Launch v)
    (c : Node.Code v.node) (fam : p.family=.shake) (width : p.n=v.n) (e : Env v z s.mem)
    (pc : s.rip = BitVec.ofNat 64 v.path) (r : Row v z s i ptr len) (k : Counters v z s i j)
    (hi : i<z.k) (hj : j<z.a) (hd : d<2^z.a) (rd : s.mem.readLE (z.sp+v.digit) 4 = d) :
    ReachesRet image (BitVec.ofNat 64 v.sibling.pc) s fun t =>
      Regs v z t ptr len ∧ Counters v z t i j ∧ MemFrame s.mem t.mem (work v z.sp) ∧
      outBytes t.mem (z.sp+v.tmp) v.n = sibling z p i d j := by
  have lo := e.lo
  have high := e.hi
  have jr : j<14 := Nat.lt_of_lt_of_le hj e.a.2
  have ib : i<35 := Nat.lt_of_lt_of_le hi e.k.2
  have fr := c.layout.frame
  have sz := l.width.2.1
  refine chain (idx s z.sp i z.a d j pc r.1.1 r.2 k.2.1 k.2.2 ib hj e.a.2 hd high
    (e.toReady.wr (by omega) (by omega)) rd) ?_
  rintro t tp ⟨t4,sv,t2,mt⟩
  refine bind (launch z t _ j tp t4 t2 (k.pass b sv).2.1 jr (by omega) high
    (mt ▸ e.toReady.wr (by omega) (by omega))) ?_
  rintro u up ru ⟨tu,u4,inputs,mu⟩
  rw [mt] at ru mu
  have f : MemFrame s.mem u.mem (work v z.sp) := by
    rw [mu];apply memFrame_write_in _ _ _ _ (by simp [work,callArea];intros;omega);exact MemFrame.refl _ _
  have eu := e.pass l (smaller (workLocal f)) ru
  have sub : (z.sub v).sp+v.node.frame=z.sp := Nat.sub_add_cancel (by omega)
  refine (c.correct fam (width.trans sz.symm) j u (z.sub v) _ v.sibling.pc
    (childEnv l c.layout eu jr) up (by rw [sub,u4]) inputs (fits hd hj e.a.2 ib) (by omega)
    (by rw [sub,mu,readLE_writeLE_self];have := l.two.2.2.2.2.1;omega) l.two.2.2.2.2.1).mono ?_
  rintro a ⟨a4,ua,fa,va⟩
  have total := (sv.trans tu).trans ua
  rw [sub] at a4
  refine ⟨r.1.pass b total a4,k.pass b total,f.trans fa ?_,?_⟩
  · have := l.width.2.2
    simp [work,callArea,Node.writes,Node.room,Args.sub];intros;omega
  · simp only [Node.value,Args.sub,sz,eu.book.sk,eu.book.pk] at va
    exact va

end SignF
end HarnessX86.Process
