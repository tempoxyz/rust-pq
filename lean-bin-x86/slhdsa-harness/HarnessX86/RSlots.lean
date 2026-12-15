import HarnessX86.RLoad
import HarnessX86.RChoose
import HarnessX86.RLoop
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

def mark (r : R) := if r.n=24 then 0 else r.idx

def beginWrites (r : R) (sp : Nat) :=
  [(sp+r.x,sp+r.x+r.n),(sp+r.kp+4,sp+r.kp+8),(sp+mark r,sp+mark r+8)]

def shortWrites (r : R) (sp : Nat) :=
  (sp+r.be+8,sp+r.be+12) :: beginWrites r sp

def laneWrites (r : R) (sp : Nat) :=
  (sp-248,sp) :: (sp+r.aa,sp+r.acc) :: (sp+r.tmp,sp+r.tmp+r.n) :: shortWrites r sp

def rowWrites (r : R) (sp : Nat) := (sp+r.acc,sp+r.acc+208) :: laneWrites r sp

/-- Nonoverlap between the moving chain buffers and the persistent loop state. -/
structure Slots (r : R) : Prop where
  keep : ∀ sp, Outside (sp+r.be) 8 (rowWrites r sp) ∧ Outside (sp+r.treeBE) 8 (rowWrites r sp) ∧
    Outside (sp+r.dp) 8 (rowWrites r sp) ∧ Outside (sp+r.dlen) 8 (rowWrites r sp) ∧
    Outside (sp+r.safe) 8 (rowWrites r sp) ∧ (r.n=24 → Outside (sp+48) 8 (rowWrites r sp)) ∧
    Outside (sp+r.kp) 4 (rowWrites r sp) ∧ Outside (sp+r.ht) 4 (rowWrites r sp) ∧
    Outside (sp+r.len) 8 (rowWrites r sp) ∧ Outside (sp+r.d) 8 (rowWrites r sp)
  chain : ∀ sp, r.n ≠ 24 → Outside (sp+r.idx) 8 (stepWrites r sp) ∧
    Outside (sp+r.idx) 8 [(sp+r.be+8,sp+r.be+12)] ∧ Outside (sp+r.idx) 8 (rateAreas sp r.acc)
  state : ∀ sp, Outside (sp+r.acc) 208 (laneWrites r sp)
  x : ∀ sp, Outside (sp+r.x) r.n [(sp+r.be+8,sp+r.be+12),(sp+r.kp+4,sp+r.kp+8),(sp+mark r,sp+mark r+8)]
  kp : ∀ sp, Outside (sp+r.kp+4) 4 [(sp+mark r,sp+mark r+8)]
  low : r.kp+8 ≤ r.aa ∧ r.be+12 ≤ r.aa ∧ mark r+8 ≤ r.aa ∧ r.treeBE+8 ≤ r.aa
  sig : r.n=24 → r.idx = 48
  fed : ∀ sp, Outside (sp+r.be) 8 (stepWrites r sp) ∧ Outside (sp+r.treeBE) 8 (stepWrites r sp)

macro "r_slots " v:term : tactic => `(tactic| (
  constructor <;> intros <;>
    simp [rowWrites,laneWrites,shortWrites,beginWrites,stepWrites,ab,mark,rateAreas,$v:term] at * <;> omega))

theorem slots16 : Slots v16 := by r_slots v16
theorem slots24 : Slots v24 := by r_slots v24
theorem slots32 : Slots v32 := by r_slots v32

theorem step_sub (l : Layout r) (f : MemFrame m m1 (stepWrites r sp)) :
    MemFrame m m1 (laneWrites r sp) := by
  have a := l.between
  have b := l.above
  exact f.mono (by simp [laneWrites,shortWrites,beginWrites,stepWrites,ab];intros;omega)

theorem lane_top (l : Layout r) (k : Slots r) (f : MemFrame m m1 (rowWrites r sp)) :
    MemFrame m m1 [(sp-248,sp+r.acc+208)] := by
  have a := l.between
  have b := l.above
  have t := l.tmp
  have x := l.xb
  have h := k.low
  exact f.mono (by simp [rowWrites,laneWrites,shortWrites,beginWrites];intros;omega)

theorem startFrame (l : Slots r) (h : m1 = startChain r m sp a i) :
    MemFrame m m1 (beginWrites r sp) ∧ m1.readLE (sp+r.kp+4) 4 = i % 256^4 ∧
    (r.n ≠ 24 → m1.readLE (sp+r.idx) 8 = i % 256^8) ∧
    outBytes m1 (sp+r.x) r.n = outBytes m (a+i*r.n) r.n := by
  rw [h]
  have ox := l.x sp
  simp only [Janus.outside_cons,Janus.outside_nil,and_true] at ox
  have ok := l.kp sp
  simp only [Janus.outside_cons,Janus.outside_nil,and_true] at ok
  unfold startChain
  simp only
  have f : MemFrame m (copyMem m (sp+r.x) (a+i*r.n) r.n) (beginWrites r sp) :=
    (copy_frame ..).mono (by simp [beginWrites];intros;omega)
  have g := memFrame_write_in f (sp+r.kp+4) 4 i (by simp [beginWrites];intros;omega)
  split
  next h24 =>
    exact ⟨g,readLE_writeLE_self ..,by intro ne;contradiction,
      by rw [out_stable _ _ _ _ _ _ (by omega),copy_out]⟩
  next h24 =>
    have ix : mark r = r.idx := ite_eq_right h24
    rw [ix] at ok ox
    refine ⟨memFrame_write_in g _ _ _ (by simp [beginWrites,ix] <;> intros <;> omega),?_,
      fun _ => readLE_writeLE_self ..,?_⟩
    · rw [readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self]
    · rw [out_stable _ _ _ _ _ _ (by omega),out_stable _ _ _ _ _ _ (by omega),copy_out]

end Recovery
end HarnessX86.Process
