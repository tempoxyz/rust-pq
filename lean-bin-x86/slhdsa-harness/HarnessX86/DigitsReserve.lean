import HarnessX86.DigitsThree
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Digits
open Arena
variable {z : D} {s t u : State} {m m1 : Memory} {sp d a n ret ptr cap off i k : Nat} {ds : List Nat} {xs : Bytes}
variable {origin last old : Nat}

variable {p q c : Nat}

structure Buffers (m : Memory) (sp origin p cap off q c : Nat) (ds : List Nat) : Prop where
  space : Space m sp off
  digits : Words m (sp+32) p cap off ds
  checks : Values m q (check c)
  pLo : Arena.base+origin ≤ p
  qLo : Arena.base+origin ≤ q
  qHi : q+12 ≤ Arena.base+off
  apart : q+12 ≤ p ∨ p+4*cap ≤ q

def enlarged (sp off last : Nat) :=
  [(sp-120,sp),(sp+32,sp+48),(Arena.base+off,Arena.base+last),(cursor,cursor+8)]

theorem reserve (a : Select z) (b : Reload z) (ar : z.pc+0x270 < 2^47)
    (s : State) (sp origin p cap off q c : Nat) (ds : List Nat)
    (v : Buffers s.mem sp origin p cap off q c ds)
    (pc : s.rip = BitVec.ofNat 64 z.filled) (h4 : s.regs 4 = BitVec.ofNat 64 sp)
    (h3 : s.regs 3 = BitVec.ofNat 64 q) (pos : 0 < ds.length) (cb : cap ≤ 128)
    (loff : origin ≤ off) (hiOff : off+1027 ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 z.merge) s fun t =>
      ∃ a k last, off ≤ last ∧ last ≤ off+1027 ∧ ds.length+3 ≤ k ∧
        Buffers t.mem sp origin a k last q c ds ∧ t.regs 4 = BitVec.ofNat 64 sp ∧
        t.regs 3 = BitVec.ofNat 64 q ∧ t.regs 6 = BitVec.ofNat 64 ds.length ∧
        MemFrame s.mem t.mem (enlarged sp off last) := by
  have e := v.space
  have w := v.digits
  have lo := e.lo
  have hi := e.hi
  have got : 0x227da0+8 ≤ Arena.base := by decide
  have bot : cursor+8 ≤ bssEnd := by decide
  have eq : Arena.base+limit = cursor := rfl
  have fit := w.fits
  have pB := w.right e.pool (by omega)
  have qB := v.qHi
  have go := a s sp ds.length cap pc h4 (by omega) hi fit cb (e.wr (by omega) (by omega)) w.count w.len
  by_cases h : ds.length+3 ≤ cap
  · simp only [ite_eq_left h] at go
    refine go.mono ?_
    rintro t ⟨t3,t6,t4,mt⟩
    refine ⟨p,cap,off,Nat.le_refl _,by omega,h,by rw [mt];exact v,t4.trans h4,t3.trans h3,t6,?_⟩
    rw [mt];exact MemFrame.refl _ _
  simp only [ite_eq_right h] at go
  refine chain go ?_
  rintro t tp ⟨t3,t6,t4,t7,t2,t1,t8,mt⟩
  have ft : MemFrame s.mem t.mem [(sp-8,sp-8+8)] := by rw [mt];exact memFrame_writeLE' _ _ _ _
  have et := e.keep ft (by simp;omega) (by simp;omega)
  have wt := w.pass ft (by simp <;> omega) (by simp;omega)
  have ra : z.reserved < 2^47 := by unfold D.reserved;omega
  let nc := wordCap cap (ds.length+3)
  have co := wordCost off nc
  have bound : ds.length+3 ≤ nc ∧ cap ≤ nc ∧ nc ≤ 256 := by unfold nc wordCap;omega
  have bd : wordEnd off nc ≤ limit := by omega
  refine chain (growWords t .reserve32 sp (sp+32) p cap ds.length 3 off z.reserved ds (.inr rfl)
    tp t4 t7 ⟨t6,t2,t1,t8⟩ et.pool wt lo (by omega) (by omega)
    (et.wr (by omega) (by omega)) (et.wr (by omega) (by omega)) ra
    (by rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]) bd) ?_
  rintro u up ⟨u4,su,pu,fu,wu⟩
  have eu := et.pass fu pu
  have f := ft.trans fu (rs'' := enlarged sp off (wordEnd off nc))
    (by simp [enlarged,updated];intros;omega)
  have qval := v.checks.pass f (by simp [enlarged,check];omega)
  refine (b u sp ds.length up u4 hi (eu.wr (by omega) (by omega)) wu.len).mono ?_
  rintro j ⟨j3,j6,j4,mj⟩
  refine ⟨wordPtr off,nc,wordEnd off nc,by omega,by omega,bound.1,?_,j4.trans u4,
    j3.trans (su.r3.trans (t3.trans h3)),j6,by rw [mj];exact f⟩
  rw [mj]
  exact ⟨eu,wu,qval,by omega,v.qLo,by omega,by omega⟩

end Digits
end HarnessX86.Process
