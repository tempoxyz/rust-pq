import HarnessX86.NChildren
import HarnessX86.NMeta
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Node
open X (fits)
variable {n : N} {z : Args} {p : Spec.Params} {i j h k a b d sp ret : Nat} {m m1 m2 : Memory}
  {s t u : State} {rs : List (Nat × Nat)}

def childFrame (n : N) (z : Args) (h k : Nat) :=
  [(z.sp-room (h+1),z.sp),(z.sp+k,z.sp+k+n.n)]

theorem childCore (ok : k+n.n ≤ n.save) (f : MemFrame m m1 (childFrame n z h k)) :
    MemFrame m m1 (core n z (h+1)) :=
  f.mono (by simp [core,childFrame];intros;omega)

theorem recurse (g : Layout n) (ih : Correct n p h) (e : Env n z (h+1) s.mem)
    (ok : k+n.n ≤ n.save) (ret : Nat) (hr : ret < 2^47) (f : fits i h) (bh : h < 2^32)
    (pc : t.rip = BitVec.ofNat 64 n.pc) (r : In (child n z k) t i h)
    (t4 : t.regs 4 = BitVec.ofNat 64 (z.sp-8)) (mt : t.mem = s.mem.writeLE (z.sp-8) 8 ret) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 z.sp ∧ saved t u ∧ MemFrame s.mem u.mem (childFrame n z h k) ∧
      outBytes u.mem (z.sp+k) n.n = value n z p s.mem i h := by
  have lo := e.lo
  have up := g.frame.1
  have sub : room (h+1) = room h+160 := by unfold room;omega
  have bound : 808 ≤ room h := by unfold room;omega
  have fr : n.frame=n.save+56 := rfl
  obtain ⟨ft,ra⟩ := retMem s.mem (by omega : 8 ≤ z.sp) hr
  rw [← mt] at ft ra
  have fi : MemFrame s.mem t.mem (inside n z (h+1)) := ft.mono (by simp [inside];intros;omega)
  have et := e.pass fi (by rw [mt];rfl)
  have eq : (child n z k).sp+n.frame=z.sp := by dsimp only [child];omega
  refine (ih t (child n z k) i ret (et.child g ok) pc (by rw [eq];exact t4) r f bh
    (by rw [eq];exact ra) hr).mono ?_
  rintro u ⟨u4,sv,fu,val⟩
  rw [eq] at u4
  refine ⟨u4,sv,ft.trans fu (by simp [childFrame,writes,child];intros;omega),?_⟩
  simp only [value,child,(e.same fi).1,(e.same fi).2] at val
  exact val

def both (n : N) (z : Args) (h : Nat) :=
  [(z.sp-room (h+1),z.sp),(z.sp+n.tmp,z.sp+n.tmp+n.n),(z.sp+n.off,z.sp+n.off+n.n)]

theorem children (g : Layout n) (a : Left n) (b : Right n) (ih : Correct n p h) (e : Env n z (h+1) s.mem)
    (pc : s.rip = BitVec.ofNat 64 n.fork) (r : Branch z s i (h+1)) (f : fits i (h+1)) (hh : h+1 < 2^32) :
    ReachesRet image (BitVec.ofNat 64 n.right) s fun t =>
      t.regs 4 = BitVec.ofNat 64 z.sp ∧ ready n z t ∧ MemFrame s.mem t.mem (both n z h) ∧
      outBytes t.mem (z.sp+n.tmp) n.n = value n z p s.mem (2*i) h ∧
      outBytes t.mem (z.sp+n.off) n.n = value n z p s.mem (2*i+1) h := by
  have lo := e.min
  have fr : n.save=n.tmp+n.n := rfl
  have sub : n.tmp=n.off+64 := rfl
  have size := g.size
  obtain ⟨l,rh⟩ := f.children
  refine chain (a z s i h pc r (by omega) e.hi rh.lt hh (e.wr (by unfold room;omega) (by omega))) ?_
  rintro t tp ⟨tIn,k,t4,mt⟩
  refine bind (recurse g ih e (k:=n.tmp) (by omega) n.left g.child.1 l
    (by omega) tp tIn t4 mt) ?_
  rintro u up ru ⟨u4,sv,fu,left⟩
  have fi := narrow (childCore (by omega) fu)
  have eu := e.pass fi (ru.trans (by rw [mt];rfl))
  refine chain (b z u i h up u4 (k.pass sv) (by omega) e.hi rh.lt hh
    (eu.wr (by unfold room;omega) (by omega))) ?_
  rintro y yp ⟨yIn,j,y4,my⟩
  refine (recurse g ih eu (k:=n.off) (by omega) n.right g.child.2 rh (by omega) yp yIn y4 my).mono ?_
  rintro w ⟨w4,sw,fw,right⟩
  refine ⟨w4,j.pass sw,fu.trans fw (by simp [both,childFrame];intros;omega),
    (bytes_frame fw _ _ (by simp [childFrame];omega)).trans left,?_⟩
  rw [right,value,(e.same fi).1,(e.same fi).2];rfl

end Node
end HarnessX86.Process
