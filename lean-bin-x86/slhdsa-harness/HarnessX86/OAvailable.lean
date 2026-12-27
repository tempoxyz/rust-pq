import HarnessX86.OReserve
import HarnessX86.OEnough
import HarnessX86.OPadding
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tail
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Buffer
variable {q : Kind} {z : Job} {t0 : State} {extra pos : Nat}

theorem lastCode (h : Real q) : Enough q ∧ Reserve q ∧ Restore q := by
  rcases h with rfl|rfl
  · exact ⟨enough32,reserve32,restore32⟩
  · exact ⟨enough64,reserve64,restore64⟩

theorem retained.pass (r : retained q z t0 s) (g : saved s t) : retained q z t0 t := by
  unfold retained at *
  split at r <;> rename_i h
  · rw [ite_eq_left h];exact r.trans g
  · rw [ite_eq_right h,g.r14,r]

def readySize (q : Kind) (z : Job) (t0 : State) (m : Memory) :=
  q.b=64 → m.readLE (z.sp+40) 8=z.len+z.prev ∧
     m.readLE (z.sp+12) 4=(t0.regs 8).toNat ∧ m.readLE (z.sp+8) 4=(t0.regs 9).toNat

def interim (q : Kind) (z : Job) :=
  [(z.sp+(if q.b=64 then 40 else 0),z.sp+(if q.b=64 then 48 else 0))]

theorem spilled (h : Real q) (e : Space q z m) (b : backup q z t0 m) :
    MemFrame m (spillTotal q z m) (interim q z) ∧ readySize q z t0 (spillTotal q z m) := by
  rcases h with rfl|rfl
  · have t : z.len+z.prev<256^8 := by have := e.max;omega
    have f : MemFrame m (spillTotal short z m) [(z.sp+40,z.sp+48)] := memFrame_writeLE' _ _ _ _
    obtain ⟨_,h8,h9⟩ := b.2 rfl
    refine ⟨f,fun _ => ⟨?_,(f.readLE _ _ (by simp)).trans h8,(f.readLE _ _ (by simp)).trans h9⟩⟩
    rw [spillTotal,ite_eq_left (show short.b=64 from rfl),readLE_writeLE_self,Nat.mod_eq_of_lt t]
  · exact ⟨MemFrame.refl _ _,fun c => False.elim ((show long.b≠64 by decide) c)⟩

theorem reserveLast (h : Real q) (e : Space q z s.mem) (b : data q z s.mem ptr cap off xs 0)
    (need : cap<xs.length+q.s) (size : xs.length+q.s≤256)
    (pc : s.rip=BitVec.ofNat 64 q.room) (c : countRegs q z t0 s xs.length) (bk : backup q z t0 s.mem) :
    ReachesRet image (BitVec.ofNat 64 q.emit) s fun t =>
      countRegs q z t0 t xs.length ∧ MemFrame s.mem t.mem (footprint q z) ∧
      ∃ ptr' cap' off', data q z t.mem ptr' cap' off' xs q.s := by
  have l := shape h
  have lo := e.lo
  have hi := e.hi
  have bd := e.budget
  obtain ⟨bot,ce,_,edge⟩ := Buffer.floor
  obtain ⟨a,d,ds⟩ := e.place l
  obtain ⟨_,go,back⟩ := lastCode h
  refine chain (go s t0 z xs.length pc c e.max (by omega) hi (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,arg,gt,mt⟩
  let v := {s with mem:=spillTotal q z s.mem}
  obtain ⟨f,u0⟩ := spilled h e bk
  have fv := keepStack b e f (by rcases h with rfl|rfl <;> simp [Kind.d,interim,short,long] <;> omega)
    (by simp [interim])
  have ev := e.pass f
  refine chain (Buffer.grow (s:=v) fv .reserve8 q.s xs.length q.s q.rt (Or.inr ⟨rfl,rfl,rfl⟩)
    need (by omega) tp t4 t7 arg lo a d (ev.wr (by omega) (by omega)) (ev.desc l) l.addr.2.2.2.2 mt) ?_
  rintro u up ⟨u4,gu,fu,bu⟩
  have f' := f.trans fu (rs'' := footprint q z) (by
    rcases h with rfl|rfl <;> simp [interim,footprint,touched,Kind.d,short,long] <;> intros <;> omega)
  have saved0 : readySize q z t0 u.mem := by
    intro w
    have d0 : q.v=104 := by rcases h with rfl|rfl <;> simp [short,long] at w ⊢
    obtain ⟨a,b,c⟩ := u0 w
    exact ⟨(fu.readLE _ _ (by simp [touched,Kind.d,d0];omega)).trans a,
      (fu.readLE _ _ (by simp [touched,Kind.d,d0];omega)).trans b,
      (fu.readLE _ _ (by simp [touched,Kind.d,d0];omega)).trans c⟩
  refine (back u t0 z xs.length up u4 (gt.pass gu) saved0 bu.vec.len hi ((e.pass f').wr (by omega) (by omega))).mono ?_
  rintro x ⟨hx,mx⟩
  rw [mx]
  exact ⟨hx,f',_,_,_,bu⟩

theorem available (h : Real q) (e : Space q z s.mem) (b : block q z t0 s xs)
    (size : xs.length+q.s≤256) (pc : s.rip=BitVec.ofNat 64 q.tail) :
    ReachesRet image (BitVec.ofNat 64 q.emit) s fun t =>
      countRegs q z t0 t xs.length ∧ MemFrame s.mem t.mem (footprint q z) ∧
      ∃ ptr' cap' off', data q z t.mem ptr' cap' off' xs q.s := by
  obtain ⟨st,bk,ptr,cap,off,v⟩ := b
  have small := v.size
  refine chain ((lastCode h).1 s t0 z xs.length cap pc st bk v.vec.head v.vec.fits (by omega)
    e.max e.countOk e.hi (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨c,mt⟩
  unfold branch at tp
  by_cases need : cap<xs.length+q.s
  · rw [ite_eq_left need] at tp
    refine (reserveLast (ptr:=ptr) (off:=off) h (by rw [mt];exact e) (by rw [mt];exact v)
      need size tp c (by rw [mt];exact bk)).mono ?_
    rintro u ⟨r,f,w⟩;rw [mt] at f;exact ⟨r,f,w⟩
  · rw [ite_eq_right need] at tp
    refine ReachesRet.done tp ?_
    rw [mt]
    exact ⟨c,MemFrame.refl _ _,ptr,cap,off,v.more (by omega)⟩

end Sha.Tail
end HarnessX86.Process
