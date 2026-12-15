import HarnessX86.DigitsMerge
import HarnessX86.DigitsReserve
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

theorem append_values (l : Values m p ds) (r : Values m (p+4*ds.length) (check c)) :
    Values m p (ds++check c) := by
  intro i hi
  by_cases lt : i < ds.length
  · rw [List.getElem_append_left lt];exact l i lt
  · rw [List.getElem_append_right (by omega)]
    have hit : i-ds.length < (check c).length := by rw [List.length_append] at hi;omega
    rw [show p+4*i = p+4*ds.length+4*(i-ds.length) by omega]
    exact r _ hit

def appendAt (m : Memory) (b q : Nat) :=
  (m.writeLE (b+8) 4 (m.readLE (q+8) 4)).writeLE b 8 (m.readLE q 8)

theorem appendAt_check (h : Values m q (check c)) (a : Nat) :
    Values (appendAt m a q) a (check c) := by
  refine check_reads _ _ _ ?_ ?_ ?_
  · unfold appendAt
    rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega),
      Nat.sub_self,Nat.pow_zero,Nat.div_one,readLE_mod _ _ _ _ (by decide)]
    exact h 0 (by simp [check])
  · unfold appendAt
    rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega),
      Nat.add_sub_cancel_left,readLE_div _ _ _ _ (by decide),Nat.mod_eq_of_lt (readLE_lt _ _ _)]
    exact h 1 (by simp [check])
  · unfold appendAt
    rw [readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self,Nat.mod_eq_of_lt (readLE_lt _ _ _)]
    exact h 2 (by simp [check])

theorem mergeHeader (v : Buffers m sp origin p cap off q c ds) (fit : ds.length+3 ≤ cap)
    (away : sp+128 ≤ d) (h : m1 = joinMem m sp d p ds.length q) :
    Words m1 d p cap off (ds++check c) ∧
    MemFrame m m1 [(sp+48,sp+56),(d,d+24),(p+4*ds.length,p+4*ds.length+12)] := by
  have lo := v.space.lo
  have bot : cursor+8 ≤ bssEnd := by decide
  have w := v.digits
  have pd := w.right v.space.pool (by omega)
  have got : 0x227da0+8 ≤ Arena.base := by decide
  have lc : (check c).length = 3 := rfl
  let a := p+4*ds.length
  let t := appendAt m a q
  let u := t.writeLE (sp+48) 8 (ds.length+3)
  have f : MemFrame m t [(a,a+12)] := by
    unfold t appendAt
    repeat' first | apply MemFrame.refl | refine memFrame_write_in ?_ _ _ _ (by simp <;> intros <;> omega)
  have g : MemFrame t u [(sp+48,sp+48+8)] := memFrame_writeLE' _ _ _ _
  have fg := f.trans g (rs'' := [(sp+48,sp+56),(a,a+12)]) (by simp;intros;omega)
  have wu : Words u (sp+32) p cap off (ds++check c) := by
    refine ⟨(fg.readLE _ _ (by simp;unfold a;omega)).trans w.count,
      (fg.readLE _ _ (by simp;unfold a;omega)).trans w.pointer,?_,?_,
      by rw [List.length_append,lc];omega,w.addr,w.prior⟩
    · have co : cursor < 2^64 := by decide
      change u.readLE (sp+48) 8 = _
      unfold u;rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega),List.length_append,lc]
    · refine append_values (w.values.pass fg (by simp;unfold a;omega)) ?_
      exact (appendAt_check v.checks a).pass g (by rw [lc];simp;unfold a;omega)
  have pu := v.space.pool.pass fg (by simp;unfold a;omega) (by simp;unfold a;omega)
  have hu : m1 = moveHeader u (sp+32) d (ds++check c).length := by
    rw [h,List.length_append,lc];unfold u t a;rw [Nat.mul_comm 4];rfl
  rw [hu]
  obtain ⟨fm,wm⟩ := Words_moved wu pu (by omega) (d:=d) (by omega)
  exact ⟨wm,fg.trans fm (by simp [a];intros;omega)⟩

end Digits
end HarnessX86.Process
