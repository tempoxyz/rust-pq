import HarnessX86.UEnc
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}

theorem frontCode (h : Real w) : Enter w ∧ Address w := by
  rcases h with rfl|rfl|rfl
  · exact ⟨start16,addr16⟩
  · exact ⟨start24,addr24⟩
  · exact ⟨start32,addr32⟩

def Format.gapAt (w : Format) (sp : Nat) := sp+w.r+w.data+1
def Format.writes (w : Format) (z : Args) := [(z.sp-1400,z.sp+w.localSz+8*w.push.length)]

theorem zero_slice (m : Memory) (a i k n : Nat) (h : i+k≤n) :
    outBytes (m.writeLE a n 0) (a+i) k=List.replicate k 0#8 := by
  rw [out_take _ _ _ (n-i) (by omega),out_drop _ _ _ _ (by omega),out_store,leZero]
  simp [List.take_replicate,Nat.min_eq_left (show k≤n-i by omega)]

theorem front (h : Real w) (e : Space w z s.mem) (pc : s.rip=BitVec.ofNat 64 w.q.thash)
    (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+(w.frame-8))) (r : argRegs z s) :
    ReachesRet image (BitVec.ofNat 64 w.start) s fun t =>
      Hold w z s t ∧ Reading w z t ∧ MemFrame s.mem t.mem (w.writes z) ∧
      slots s t.mem (z.sp+w.localSz) w.push ∧
      outBytes t.mem (z.sp+w.buf) 22=(adrs s.mem z.addr).compress ∧
      outBytes t.mem (w.gapAt z.sp) w.gap=List.replicate w.gap 0#8 := by
  obtain ⟨enter,enc⟩ := frontCode h
  have l := layout h
  have frame := l.sz
  have off : w.r+w.clr≤w.localSz := l.off
  have bl := l.bufLo
  have gap := l.data
  have hi := e.hi
  have lo := e.lo
  have n := l.known.shape.min
  have hd := e.dstHi
  have ne := e.addr
  have loc : w.r=w.buf+22 := rfl
  refine chain (enter s z pc h4 r (by omega) hi (by omega) (e.wr (by omega) (by omega)) e.rom.fill) ?_
  rintro t tp ⟨t4,t7,t6,t2,mt,rt,inT⟩
  let p := spill s (z.sp+w.localSz) w.push
  have f0 : MemFrame s.mem p [(z.sp+w.localSz,z.sp+w.localSz+8*w.push.length)] := spill_frame _ _ _
  have f1 : MemFrame p (stackInit w z s) [(z.sp+40,z.sp+48)] := by
    unfold stackInit;split
    · exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp <;> intros <;> omega)
    · exact MemFrame.refl _ _
  have f2 : MemFrame (stackInit w z s) t.mem [(z.sp-8,z.sp)] := by
    rw [mt];exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp;intros;omega)
  have ft : MemFrame s.mem t.mem (w.writes z) :=
    (f0.trans (rs'':=w.writes z) f1 (by simp [Format.writes];intros;omega)).trans f2
      (by simp [Format.writes];intros;omega)
  have et := e.pass ft (by simp [Format.writes] <;> omega)
  refine chain (memset_zero t tp (z.sp+w.r) w.clr (z.sp-8) w.cleared t7 t6 t2 t4 (by omega)
    (et.wr (by omega) (by omega)) (by omega) (by omega) l.clear
    (by rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by have := l.clear;omega)])
    (accessible_read_of_write _ (et.wr (by omega) (by omega)))) ?_
  rintro u up ⟨_,u4,g,mu⟩
  have f3 : MemFrame t.mem u.mem [(z.sp+w.r,z.sp+w.r+w.clr)] := by
    rw [mu];exact memFrame_writeLE' _ _ _ _
  have fu : MemFrame s.mem u.mem (w.writes z) :=
    ft.trans f3 (by simp [Format.writes];intros;omega)
  have eu := e.pass fu (by simp [Format.writes] <;> omega)
  refine (enc s u z up (by rw [u4,Nat.sub_add_cancel (by omega)]) (rt.pass g)
    (inT.pass g) (by omega) e.addrHi e.full (eu.wr (by omega) (by omega)) eu.addrR).mono ?_
  rintro y ⟨y4,ry,rd,my⟩
  obtain ⟨f4,addr⟩ := encode u.mem (z.sp+w.buf) z.addr
  rw [← my] at f4 addr
  have d : MemFrame (stackInit w z s) y.mem [(z.sp-8,z.sp),(z.sp+w.buf,z.sp+w.localSz)] := by
    have b : MemFrame t.mem y.mem [(z.sp+w.buf,z.sp+w.localSz)] :=
      f3.trans f4 (by simp;intros;omega)
    exact f2.trans b (by simp <;> intros <;> omega)
  refine ⟨⟨y4,ry,?_⟩,rd,fu.trans f4 (by simp [Format.writes];intros;omega),
    (spill_ok _ _ _).frame (f1.trans (rs'':=w.slice z) d (by simp [Format.slice];intros;omega))
      (by simp [Format.slice]),?_,?_⟩
  · intro small
    rw [d.readLE _ _ (by simp <;> omega),stackInit,ite_eq_left small,readLE_writeLE_self,
      Nat.mod_eq_of_lt (by omega)]
  · rw [addr,adrs_frame fu _ (by simp [Format.writes] <;> omega)]
  · rw [bytes_frame f4 _ _ (by simp [Format.gapAt] <;> omega),mu,Format.gapAt,
      Nat.add_assoc (z.sp+w.r),zero_slice _ _ _ _ _ (by omega)]

end Sha.Thash
end HarnessX86.Process
