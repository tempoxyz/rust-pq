import HarnessX86.OGrowCall
import HarnessX86.OGrowBack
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

variable {pad : Bool}

theorem growth (h : Real q) (pad : Bool) : GrowCall q pad ∧ GrowBack q pad := by
  rcases h with rfl|rfl <;> cases pad
  · exact ⟨growCall32M,growBack32M⟩
  · exact ⟨growCall32Z,growBack32Z⟩
  · exact ⟨growCall64M,growBack64M⟩
  · exact ⟨growCall64Z,growBack64Z⟩

theorem keepStack (b : data q z m ptr cap off xs extra) (e : Space q z m)
    (f : MemFrame m m1 rs) (hd : Outside (q.d z) 24 rs)
    (hs : Outside 0 z.sp rs) : data q z m1 ptr cap off xs extra := by
  have := e.lo
  have := b.vec.fits
  obtain ⟨bot,ce,_,ed⟩ := Buffer.floor
  have bot0 : 0x227db0≤cursor := by omega
  exact b.pass f hd (fun p => hs.of_sub (by omega) (by have := b.range p;omega))
    (b.pool.pass f (hs.of_sub (by omega) (by omega)) (hs.of_sub (by omega) (by omega)))

theorem growOne (h : Real q) (e : Space q z s.mem) (b : data q z s.mem ptr cap off xs 0)
    (eq : xs.length=cap) (size : xs.length<256)
    (pc : s.rip=BitVec.ofNat 64 (growPC q pad)) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (ht : s.regs q.ti=BitVec.ofNat 64 xs.length)
    (st : savedT q z t0 s (subtotal z pad)) (aux : extraRegs q z s pad)
    (bk : backup q z t0 s.mem) (sum : tally q z s.mem (subtotal z pad)) :
    ReachesRet image (BitVec.ofNat 64 (afterPC q pad)) s fun t =>
      MemFrame s.mem t.mem (side q z) ∧
      ∃ ptr' cap' off', data q z t.mem ptr' cap' off' xs 1 ∧ Have q z t0 t ptr' cap' xs.length pad := by
  have l := shape h
  have lo := e.lo
  have hi := e.hi
  have bd := e.budget
  have large := l.vec
  have ar := l.addr
  obtain ⟨bot,ce,_,edge⟩ := Buffer.floor
  obtain ⟨a,d,ds⟩ := e.place l
  obtain ⟨go,back⟩ := growth h pad
  refine chain (go s t0 z xs.length pc h4 ht st aux (by omega) (by omega) hi
    (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,gt,mt⟩
  let v := {s with mem:=beforeGrow q z s.mem xs.length}
  let ws := [(z.sp+(if q.b=64 then 16 else 0),z.sp+(if q.b=64 then 24 else 0))]
  have f : MemFrame s.mem v.mem ws := by
    unfold v beforeGrow
    split
    · rename_i w;simp only [ws,ite_eq_left w];exact memFrame_writeLE' _ _ _ _
    · exact MemFrame.refl _ _
  have fv := keepStack b e f (by rcases h with rfl|rfl <;> simp [Kind.d,ws,short,long] <;> omega)
    (by simp [ws])
  have ev := e.pass f
  have hr : resumePC q pad<2^47 := by unfold resumePC;split <;> omega
  refine chain (Buffer.grow (s:=v) fv .one8 1 0 0 (resumePC q pad) (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
    (by omega) (by omega) tp t4 t7 ⟨rfl,rfl⟩ lo a d (ev.wr (by omega) (by omega)) (ev.desc l) hr mt) ?_
  rintro u up ⟨u4,gu,fu,bu⟩
  have f' := f.trans fu (rs'' := side q z) (by
    rcases h with rfl|rfl <;> simp [ws,side,touched,Kind.d,short,long] <;> intros <;> omega)
  have spot : q.b=64 → u.mem.readLE (z.sp+16) 8=xs.length := by
    intro w
    have d : q.v=104 := by rcases h with rfl|rfl <;> simp [short,long] at w ⊢
    rw [fu.readLE _ _ (by simp [touched,Kind.d,d];omega)]
    dsimp only [v,beforeGrow]
    rw [ite_eq_left w,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  refine (back u t0 z xs.length _ _ up u4 (Aux.pass h gt gu) (backup.pass h bk e f')
    (tally.pass h sum e f') spot bu.vec.head bu.vec.pointer hi ((e.pass f').wr (by omega) (by omega))).mono ?_
  rintro x ⟨hx,mx⟩
  rw [mx]
  exact ⟨f',_,_,_,bu,hx⟩

end Sha.Tail
end HarnessX86.Process
