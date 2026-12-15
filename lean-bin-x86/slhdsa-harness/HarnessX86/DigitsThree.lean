import HarnessX86.DigitsSelect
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

variable {c p : Nat}

theorem reset_ok (e : Space m sp off) (r : Nat) (le : r < 2^47)
    (h : m1 = reset m sp r) :
    MemFrame m m1 [(sp-8,sp),(sp+8,sp+32)] ∧ Space m1 sp off ∧
    m1.readLE (sp-8) 8 = r ∧ Words m1 (sp+8) 4 0 off [] := by
  have lo := e.lo
  have got : 0x227da0+8 ≤ cursor := by decide
  have bot : cursor+8 ≤ bssEnd := by decide
  have f : MemFrame m m1 [(sp-8,sp),(sp+8,sp+32)] := by
    rw [h];unfold reset
    repeat' first | apply MemFrame.refl | refine memFrame_write_in ?_ _ _ _ (by simp <;> intros <;> omega)
  refine ⟨f,e.keep f (by simp;omega) (by simp;omega),?_,?_,?_,?_,by simp [Values],by simp,by decide,by omega⟩
  all_goals
    rw [h];unfold reset
    try simp only [Nat.add_assoc,Nat.reduceAdd]
    repeat' first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    try rw [Nat.mod_eq_of_lt (by omega)]
    try rfl

theorem check_reads (m : Memory) (p c : Nat) (x : m.readLE p 4 = c/256%16)
    (y : m.readLE (p+4) 4 = c/16%16) (z : m.readLE (p+8) 4 = c%16) :
    Values m p (check c) := by
  intro i hi
  have h : i < 3 := hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl
  · exact x
  · exact y
  · exact z

theorem fill_ok (h : m1 = fill m sp p c) (lo : p+16 ≤ sp) :
    MemFrame m m1 [(sp+24,sp+32),(p,p+12)] ∧ Values m1 p (check c) := by
  rw [h]
  unfold fill
  constructor
  · repeat' first | apply MemFrame.refl | refine memFrame_write_in ?_ _ _ _ (by simp <;> intros <;> omega)
  refine check_reads _ _ _ ?_ ?_ ?_
  all_goals
    repeat' first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]

def extra (sp off next : Nat) :=
  [(sp-120,sp),(sp+8,sp+32),(Arena.base+off,Arena.base+next),(cursor,cursor+8)]

theorem makeCheck (b : Pack z) (f : Fill z) (ar : z.pc+0x270 < 2^47)
    (s : State) (sp c off : Nat) (e : Space s.mem sp off)
    (pc : s.rip = BitVec.ofNat 64 z.pack) (r4 : s.regs 4 = BitVec.ofNat 64 sp)
    (r5 : s.regs 5 = BitVec.ofNat 64 c) (hc : c ≤ 960) (bd : off+19 ≤ limit) :
    let next := wordEnd off 4
    ReachesRet image (BitVec.ofNat 64 z.filled) s fun u =>
      u.regs 4 = BitVec.ofNat 64 sp ∧ u.regs 3 = BitVec.ofNat 64 (wordPtr off) ∧
      Space u.mem sp next ∧ Values u.mem (wordPtr off) (check c) ∧
      MemFrame s.mem u.mem (extra sp off next) := by
  have lo := e.lo
  have hi := e.hi
  have got : 0x227da0+8 ≤ Arena.base := by decide
  have eq : Arena.base+limit = cursor := rfl
  have bot : cursor+8 ≤ bssEnd := by decide
  have ra : z.init3 < 2^47 := by unfold D.init3;omega
  have r := wordCost off 4
  intro next
  have hiN : next ≤ limit := by unfold next;omega
  refine chain (b s sp c pc r4 r5 hc (by omega) hi (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,t5,t3,t14,mt⟩
  obtain ⟨ft,et,rt,vt⟩ := reset_ok e z.init3 ra mt
  refine chain (growWords t .one32 sp (sp+8) 4 0 0 0 off z.init3 [] (.inl rfl) tp t4 t7 ⟨rfl,rfl⟩
    et.pool vt lo (by omega) (by omega) (et.wr (by omega) (by omega)) (et.wr (by omega) (by omega))
    ra rt hiN) ?_
  rintro u up ⟨u4,su,pu,fu,wu⟩
  have eu := et.pass fu pu
  refine (f u sp (wordPtr off) c up u4 (su.r5.trans t5) (su.r3.trans t3) (su.r14.trans t14)
    hc (by omega) hi (eu.wr (by omega) (by omega)) (pu.wr (by omega) (by omega)) wu.count wu.pointer).mono ?_
  rintro w ⟨w4,w3,mw⟩
  obtain ⟨fw,vw⟩ := fill_ok mw (by omega)
  have f1 := ft.trans fu (rs'' := extra sp off next)
    (by simp [extra,updated];unfold next;intros;omega)
  exact ⟨w4.trans u4,w3,eu.keep fw (by simp;omega) (by simp;omega),vw,
    f1.trans fw (by simp [extra];unfold next;intros;omega)⟩

end Digits
end HarnessX86.Process
