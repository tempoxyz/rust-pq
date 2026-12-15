import HarnessX86.DigitsSpace
import HarnessX86.DigitsSave
import HarnessX86.DigitsShift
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

structure Front (z : D) : Prop where
  size : 0 < z.n ∧ z.n ≤ 32
  bound : z.pc+0x270 < 2^47
  enter : Enter z
  high : High z
  low : Low z
  test : Test z
  resume : Resume z
  save : Save z

theorem front16 : Front d16 :=
  ⟨by decide,by decide,enter16,high16,low16,test16,resumed16,save16⟩

theorem front24 : Front d24 :=
  ⟨by decide,by decide,enter24,high24,low24,test24,resumed24,save24⟩

theorem front32 : Front d32 :=
  ⟨by decide,by decide,enter32,high32,low32,test32,resumed32,save32⟩

theorem Front.room (c : Front z) (s : State) (sp origin ptr cap off : Nat) (ds : List Nat)
    (v : VecState s.mem sp origin ptr cap off ds) (pc : s.rip = BitVec.ofNat 64 z.test)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (h0 : s.regs 0 = BitVec.ofNat 64 ptr)
    (h13 : s.regs 13 = BitVec.ofNat 64 ds.length) (hl : ds.length < 64) :
    ReachesRet image (BitVec.ofNat 64 z.save) s fun u =>
      ∃ p k last, off ≤ last ∧ ds.length < k ∧ VecState u.mem sp origin p k last ds ∧
        saved s u ∧ u.regs 4 = BitVec.ofNat 64 sp ∧ u.regs 0 = BitVec.ofNat 64 p ∧
        MemFrame s.mem u.mem (region sp origin last) := by
  have e := v.space
  have w := v.words
  have lo := e.lo
  have hi := e.hi
  have bot : cursor+8 ≤ bssEnd := by decide
  have got : 0x227da0+8 ≤ cursor := by decide
  have go := c.test s sp ds.length cap pc h4 h13 (by omega) hi w.fits v.budget.capped w.count
    (e.wr (by omega) (by omega))
  by_cases h : ds.length = cap
  · simp only [ite_eq_left h] at go
    refine chain go ?_
    rintro t tp ⟨st,_,t4,t7,mt⟩
    have ft : MemFrame s.mem t.mem [(sp-8,sp-8+8)] := by rw [mt];exact memFrame_writeLE' _ _ _ _
    have et := e.keep ft (by simp <;> omega) (by simp <;> omega)
    have wt : Words t.mem (sp+8) ptr cap off ds := by
      by_cases pos : 0 < cap
      · have := w.right e.pool pos
        have := w.fits
        exact w.pass ft (by simp <;> omega) (by simp <;> omega)
      have nil : ds.length = 0 := by omega
      exact ⟨(ft.readLE _ _ (by simp <;> omega)).trans w.count,(ft.readLE _ _ (by simp <;> omega)).trans w.pointer,
        (ft.readLE _ _ (by simp <;> omega)).trans w.len,fun i hi => by omega,w.fits,w.addr,w.prior⟩
    obtain ⟨bd,ok,fit⟩ := v.budget.more ds.length hl h
    have ra : z.resume < 2^47 := by have := c.bound;unfold D.resume;omega
    refine chain (growWords t .one32 sp (sp+8) ptr cap 0 0 off z.resume ds (.inl rfl) tp t4 t7
      ⟨rfl,rfl⟩ et.pool wt lo (by omega) (by omega)
      (et.wr (by omega) (by omega)) (et.wr (by omega) (by omega)) ra
      (by rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]) bd) ?_
    rintro u up ⟨u4,su,pu,fu,wu⟩
    have eu := et.pass fu pu
    have hp : u.mem.readLE (sp+16) 8 = wordPtr off := wu.pointer
    refine (c.resume u sp (wordPtr off) up u4 hi (eu.wr (by omega) (by omega)) hp).mono ?_
    rintro q ⟨sq,q4,q0,mq⟩
    have info := wordCost off (wordCap cap 0)
    have start := v.budget.lo
    have maxc : cap ≤ wordCap cap 0 := by unfold wordCap;omega
    refine ⟨wordPtr off,wordCap cap 0,wordEnd off (wordCap cap 0),by omega,fit,
      by rw [mq];exact ⟨eu,wu,ok⟩,(st.trans su).trans sq,q4.trans u4,q0,?_⟩
    rw [mq]
    exact ft.trans fu (by simp [region,updated];intros;omega)
  · simp only [ite_eq_right h] at go
    refine go.mono ?_
    rintro t ⟨st,t0,t4,mt⟩
    have := w.fits
    refine ⟨ptr,cap,off,Nat.le_refl _,by omega,by rw [mt];exact v,st,t4.trans h4,t0.trans h0,?_⟩
    rw [mt];exact MemFrame.refl _ _

end Digits
end HarnessX86.Process
