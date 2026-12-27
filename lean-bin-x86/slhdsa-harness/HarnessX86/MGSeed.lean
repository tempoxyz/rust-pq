import HarnessX86.MGBegin
import HarnessX86.MGCounter
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Mgf
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (sha width)
variable {wide : Bool} {i0 idx out seed pos want dest h baseOff left budget : Nat}

theorem partial_pass (e : Inputs wide sp seed len origin m xs)
    (f : MemFrame m m1 (partialArea wide sp off)) (o : origin≤off) :
    Inputs wide sp seed len origin m1 xs :=
  e.pass (f.mono (by simp [bodyArea,partialArea];intros;omega))

theorem dim (wide : Bool) :
    scratch wide+24≤top wide ∧ 72≤top wide ∧ digest wide+width wide=top wide ∧
    acc wide+24≤top wide ∧ top wide≤144 := by cases wide <;> decide

theorem completed (e : Scratch.Space sp h m) (p : Pool m off)
    (lb : sp≤d) (_ub : d+24≤sp+h) (v : Vec m d ptr cap off ys) (hd : 0<cap)
    (val0 : outBytes m ptr len=xs) (sz : xs.length=len) (en : len≤cap) :
    MemFrame m (mark m d len) [(d+16,d+24)] ∧ Pool (mark m d len) off ∧
    Vec (mark m d len) d ptr cap off xs := by
  have lo := e.low
  obtain ⟨bot,ce,ct,_⟩ := Buffer.floor
  obtain ⟨l,_,u⟩ := v.right p hd
  have f : MemFrame m (mark m d len) [(d+16,d+24)] :=
    (memFrame_writeLE' ..).mono (by simp <;> intros <;> omega)
  refine ⟨f,p.pass f (by simp;omega) (by simp;omega),
    (f.readLE _ _ (by simp)).trans v.head,(f.readLE _ _ (by simp)).trans v.pointer,?_,?_,
    by omega,v.addr,v.prior⟩
  · rw [mark,readLE_writeLE_self,sz,Nat.mod_eq_of_lt (by omega)]
  · rw [sz,bytes_frame f _ _ (by simp;omega),val0]

theorem seedCopy (e : Inputs wide sp seed len origin s.mem xs) (p : Pool s.mem off)
    (o : origin≤off) (cost : off+len≤limit)
    (pc : s.rip=BitVec.ofNat 64 (header wide)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (g : track wide s len i) :
    ReachesRet image (BitVec.ofNat 64 (extend wide)) s fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ track wide u len i ∧ current wide u (Arena.base+off) 0 ∧
      MemFrame s.mem u.mem (partialArea wide sp off) ∧ Pool u.mem (off+len) ∧
      Vec u.mem (sp+scratch wide) (Arena.base+off) len (off+len) [] ∧
      outBytes u.mem (Arena.base+off) len=xs := by
  have lo := e.space.low
  have hi := e.space.high
  obtain ⟨sl,sh,lb,_,_⟩ := e.facts
  have dim0 := dim wide
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  refine chain (ask wide s sp len i pc h4 g (by omega) hi (e.space.wr (by omega) (by omega))) ?_
  rintro t tp ⟨tg,tr,mt⟩
  refine chain (Scratch.fresh e.space p tr tp mt (by cases wide <;> decide) (by omega)
    (by omega) (by omega) cost) ?_
  rintro u up ⟨u4,gu,fu,pu,vu⟩
  have f : MemFrame s.mem u.mem (partialArea wide sp off) :=
    fu.mono (by simp [Scratch.freshArea,partialArea];intros;omega)
  have eu := partial_pass e f o
  refine chain (toSeed wide u sp len i _ seed up u4 (tg.pass gu) (by omega) hi
    (eu.space.wr (by omega) (by omega)) pu.got eu.address vu.pointer vu.len) ?_
  rintro w wp ⟨wg,wc,wr,mw⟩
  refine (Scratch.copyToHeap eu.space pu wr wp mw (by cases wide <;> decide)
    (by omega) (by omega) (by omega) (by omega) (pu.rd sl (by omega))).mono ?_
  rintro x ⟨x4,gx,fx,px,val0⟩
  rw [eu.value] at val0
  exact ⟨x4,wg.pass gx,wc.pass gx,f.trans fx (by simp [partialArea];intros;omega),px,
    vu.frame fx (by simp;omega) (by simp;omega),val0⟩

theorem seedGrow (e : Inputs wide sp seed len origin s.mem xs) (p : Pool s.mem off)
    (o : origin≤off) (cost : off+len+2*len≤limit)
    (pc : s.rip=BitVec.ofNat 64 (header wide)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (g : track wide s len i) :
    ReachesRet image (BitVec.ofNat 64 (ready wide)) s fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ track wide u len i ∧ MemFrame s.mem u.mem (partialArea wide sp off) ∧
      Pool u.mem (off+len+2*len) ∧
      Vec u.mem (sp+scratch wide) (Arena.base+(off+len)) (2*len) (off+len+2*len) xs := by
  have lo := e.space.low
  have hi := e.space.high
  have lb := e.facts.min
  have ub := e.facts.max
  have dim0 := dim wide
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  refine chain (seedCopy e p o (by omega) pc h4 g) ?_
  rintro t tp ⟨t4,tg,tc,f,pt,vt,val0⟩
  have et := partial_pass e f o
  refine chain (needFour wide t sp len i _ tp t4 tg tc (by omega) hi (et.space.wr (by omega) (by omega))
    vt.head ub) ?_
  rintro u up ⟨ug,ur,mu⟩
  let w := {t with mem:=mark t.mem (sp+scratch wide) len}
  obtain ⟨fw,pw,vw⟩ := completed et.space pt (by omega) (by omega) vt (by omega) val0
    (by rw [← e.value,out_len]) (by omega)
  have ew : Scratch.Space sp (top wide) w.mem := et.space.pass fw (by simp;omega)
  refine (Scratch.reserve ew pw vw ur up mu (by cases wide <;> decide) (by omega) (by omega)
    (by simp [Method.alloc,Method.minCap];omega) cost).mono ?_
  rintro a ⟨a4,ga,fa,pa,va⟩
  exact ⟨a4,ug.pass ga,f.trans (fw.trans fa (rs'':=partialArea wide sp off)
    (by simp [partialArea,Scratch.touched];intros;omega)) (fun _ _ q => ⟨q,q⟩),pa,va⟩


end Sha.Mgf
end HarnessX86.Process
