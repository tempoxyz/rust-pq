import HarnessX86.MChild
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

def Stored (w : M) (z : Args) (s : State) (origin j : Nat) (xs : Bytes) :=
  Regs w z s j xs.length ∧ ∃ ptr cap off, Held w z s.mem origin ptr cap off xs ∧
    s.regs w.q.pr=BitVec.ofNat 64 ptr

theorem Code.step (c : Code w) (pr : SignChain.Params w.c p)
    (e : Env w z s.mem p.hp pk sk) (pc : s.rip=BitVec.ofNat 64 w.head)
    (r : At w z s origin j xs) (hj : j<p.hp) (budget : origin+4*(xs.length+w.n) ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 (if j+1=p.hp then w.stop else w.head)) s fun t =>
      t.regs 3=s.regs 3 ∧ MemFrame s.mem t.mem (area w z.sp origin) ∧
      Stored w z t origin (j+1) (xs ++ point z p pk sk j) := by
  have l := c.layout
  have lo := e.space.lo
  have hi := e.space.hi
  have v : 640≤w.v.save := c.wots.body.layout.main.size.1
  obtain ⟨row,pt,ct,o,h⟩ := r
  refine bind (c.child pr e pc row hj) ?_
  rintro t tp rt ⟨r1,t3,ft,it⟩
  have et := e.pass l (small (origin:=origin) ft) rt
  have args : Append.inputs w.q t z.sp pt xs.length := by
    have mode := l.mode.1
    refine ⟨by omega,by omega,by omega,fun _=>r1.2.2,?_⟩
    intro nz
    obtain ⟨a,d⟩ := l.mode.2.2 nz
    rw [a,d];exact r1.1.2.1
  have size := l.width.2.1
  refine bind (c.append.run tp r1.1.1 args (by omega) (by omega) et.space.al
    (et.space.wr (by omega) (by omega)) (transfer l h lo ft) (by omega)) ?_
  rintro u up ru ⟨fu,ptr,cap,o1,b,⟨u4,ur,ul,k,_⟩⟩
  rw [size,it] at b
  rw [size] at ul
  have f := ft.trans fu (rs'' := area w z.sp origin)
    (by simp [area,childArea,Append.area,l.mode.2.1];intros;omega)
  have eu := e.pass l f (ru.trans rt)
  obtain ⟨k3,k15,ka,kj⟩ := l.preserved
  have r2 : Regs w z u j (xs.length+w.n) :=
    ⟨⟨u4,(k _ ka).trans r1.1.2.1,(k _ k15).trans r1.1.2.2⟩,(k _ kj).trans r1.2.1,ul⟩
  have upper := e.height.2
  refine (c.turn u z j p.hp ptr _ up r2 ur hj upper hi
    (eu.space.wr (by omega) (by omega)) (Verify.lowWord eu.book.hg (by omega))).mono ?_
  rintro a ⟨r3,a3,ap,am⟩
  refine ⟨(a3.trans (k _ k3)).trans t3,by rw [am];exact f,?_,ptr,cap,o1,by rw [am];exact b,ap⟩
  rw [List.length_append,point_length pr.fam,pr.width];exact r3

theorem Code.path (c : Code w) (pr : SignChain.Params w.c p)
    (budget : origin+4*((w.c.wlen+p.hp)*w.n) ≤ limit) (fuel : Nat)
    (e : Env w z s.mem p.hp pk sk) (pc : s.rip=BitVec.ofNat 64 w.head)
    (r : At w z s origin j (block z p md sk pk j)) (left : j+fuel+1=p.hp) :
    ReachesRet image (BitVec.ofNat 64 w.stop) s fun t =>
      t.regs 3=s.regs 3 ∧ MemFrame s.mem t.mem (area w z.sp origin) ∧
      Stored w z t origin p.hp (Spec.xmssSign p md sk z.kp pk (ad z)) := by
  induction fuel generalizing s j with
  | _ =>
    have cost : (w.c.wlen+j+1)*w.n ≤ (w.c.wlen+p.hp)*w.n := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at cost
    have st := c.step pr e pc r (by omega) (by rw [blockSize pr];omega)
    rw [← blockStep] at st
    first
    | rw [show j+1=p.hp by omega,ite_eq_left rfl,blockEq] at st
      exact st
    | rename_i n ih
      rw [ite_eq_right (by omega : j+1≠p.hp)] at st
      refine bind st ?_
      rintro t tp rt ⟨t3,ft,rg,p0,c0,o0,buf,_⟩
      refine (ih (e.pass c.layout ft rt) tp ⟨rg,p0,c0,o0,buf⟩ (by omega)).mono ?_
      rintro u ⟨u3,fu,a⟩
      exact ⟨u3.trans t3,ft.trans fu (fun _ _ o => ⟨o,o⟩),a⟩

end SignTree
end HarnessX86.Process
