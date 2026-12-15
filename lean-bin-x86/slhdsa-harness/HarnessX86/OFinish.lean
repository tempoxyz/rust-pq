import HarnessX86.OEmit
import HarnessX86.OAvailable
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

theorem wideCount (x : Nat) (hx : x<2^64) :
    Spec.toByte x 16=leBytes 0 8++Spec.toByte x 8 := by
  change Spec.toByte x (8+8)=_
  unfold Spec.toByte
  rw [List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  have h : x<2^(8*(8+8-1-i)) :=
    Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h,Nat.zero_div]

def lastArea (q : Kind) (z : Job) (ptr n : Nat) :=
  [(z.sp+16,z.sp+24),(z.sp+72,z.sp+80),(ptr+n,ptr+n+q.s)]

theorem putCount_ok (h : Real q) (m : Memory) (n ptr : Nat) (ht : z.len+z.prev<2^32)
    (hd : ptr+n+q.s≤z.sp) (hi : z.sp≤2^47) :
    let x := putCount q z m ptr n
    MemFrame m x (lastArea q z ptr n) ∧ blockSlots q z x ptr (n+q.s) ∧
      outBytes x (ptr+n) q.s=Spec.toByte z.bits q.s := by
  intro x
  rcases h with rfl|rfl
  · have n8 : ptr+n+8≤z.sp := hd
    refine ⟨?_,fun _ => ?_,?_⟩
    · dsimp [x,putCount,short]
      iterate 3 apply memFrame_write_in _ _ _ _ (by simp [lastArea] <;> intros <;> omega)
      exact MemFrame.refl _ _
    · simp (disch:=omega) [x,putCount,short,readLE_writeLE_disjoint,readLE_writeLE_self,
        Nat.mod_eq_of_lt (show ptr<256^8 by omega),Nat.mod_eq_of_lt (show n+8<256^8 by omega)]
    · simp (disch:=omega) [x,putCount,short,out_stable,out_store,leBytes_rev]
  · have n8 : z.bits<2^64 := by unfold Job.bits;omega
    refine ⟨?_,fun sm => False.elim ((show long.b≠64 by decide) sm),?_⟩
    · dsimp [x,putCount,long]
      iterate 2 apply memFrame_write_in _ _ _ _ (by simp [lastArea] <;> intros <;> omega)
      exact MemFrame.refl _ _
    · simp only [x,putCount,long,Nat.reduceEqDiff,ite_false]
      rw [out_join _ (ptr+n) 8 8,out_store,out_stable _ _ _ _ _ _ (by omega),out_store,
        leBytes_rev,wideCount _ n8]

structure Output (q : Kind) (z : Job) (t0 t : State) (ptr off : Nat) (xs : Bytes) : Prop where
  regs : blockRegs q z t0 t ptr xs.length
  slots : blockSlots q z t.mem ptr xs.length
  pool : Pool t.mem off
  past : z.origin≤off
  cost : off≤z.origin+1040
  low : Arena.base+z.origin≤ptr
  high : ptr+xs.length≤cursor
  value : outBytes t.mem ptr xs.length=xs

theorem emit (h : Real q) (e : Space q z s.mem)
    (b : data q z s.mem ptr cap off xs q.s) (size : xs.length+q.s≤256)
    (pc : s.rip=BitVec.ofNat 64 q.emit) (rg : countRegs q z t0 s xs.length) :
    ReachesRet image (BitVec.ofNat 64 q.next) s fun t =>
      MemFrame s.mem t.mem (footprint q z) ∧ Output q z t0 t ptr off (xs++Spec.toByte z.bits q.s) := by
  have l := shape h
  have lo := e.lo
  have hi := e.hi
  have ns := l.bits
  have fit := b.fits
  have cost := b.bound
  obtain ⟨a,_,u⟩ := b.range (by omega)
  obtain ⟨bot,ce,_,_⟩ := Buffer.floor
  have go : Emit q := by rcases h with rfl|rfl;exact emit32;exact emit64
  refine (go s t0 z xs.length ptr pc rg b.vec.pointer e.max hi (e.wr (by omega) (by omega))
    (by omega) (b.rangeWrite (by omega))).mono ?_
  rintro t ⟨g,mt⟩
  have facts := putCount_ok h s.mem xs.length ptr e.max (by omega) (by omega)
  dsimp only at facts
  rw [← mt] at facts
  obtain ⟨f,sl,val⟩ := facts
  have sz : (xs++Spec.toByte z.bits q.s).length=xs.length+q.s := by rw [List.length_append,Digest.tlen]
  have fr : MemFrame s.mem t.mem (footprint q z) := by
    rcases h with rfl|rfl
    · exact f.mono (by simp [lastArea,footprint,short,Kind.d] at *;intros;omega)
    · rw [mt]
      dsimp [putCount,long]
      change xs.length+16≤cap at fit
      iterate 2 apply memFrame_write_in _ _ _ _ (by simp [footprint,Kind.d];intros;omega)
      exact MemFrame.refl _ _
  have p := b.pool.pass f (by simp [lastArea];omega) (by simp [lastArea];omega)
  refine ⟨fr,by rw [sz];exact g,by rw [sz];exact sl,p,b.start,by omega,a,by omega,?_⟩
  rw [sz,out_join,bytes_frame f _ _ (by simp [lastArea];omega),b.vec.value,val]

end Sha.Tail
end HarnessX86.Process
