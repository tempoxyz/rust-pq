import HarnessX86.REnter
import HarnessX86.RSlots
import HarnessX86.Digits
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

open Arena

structure Book (r : R) (z : Args) (m : Memory) : Prop where
  dst : m.readLE (z.sp+r.d) 8 = z.d
  height : m.readLE (z.sp+r.ht) 4 = z.hp
  len : m.readLE (z.sp+r.len) 8 = r.sigLen z.hp
  sig : r.n = 24 → m.readLE (z.sp+48) 8 = z.sig

theorem Book.pass (h : Book r z m) (f : MemFrame m m1 rs)
    (a : Outside (z.sp+r.d) 8 rs) (b : Outside (z.sp+r.ht) 4 rs)
    (c : Outside (z.sp+r.len) 8 rs) (d : r.n=24 → Outside (z.sp+48) 8 rs) : Book r z m1 :=
  ⟨(f.readLE _ _ a).trans h.dst,(f.readLE _ _ b).trans h.height,(f.readLE _ _ c).trans h.len,
    fun n => (f.readLE _ _ (d n)).trans (h.sig n)⟩

structure Pts (r : R) (z : Args) (m : Memory) : Prop where
  tree : m.readLE (z.sp+r.frame+8) 8 = z.tree
  layer : m.readLE (z.sp+r.frame+16) 4 = z.layer

theorem Pts.pass (h : Pts r z m) (f : MemFrame m m1 rs)
    (a : Outside (z.sp+r.frame) 20 rs) : Pts r z m1 :=
  ⟨(f.readLE _ _ (a.of_sub (by omega) (by omega))).trans h.tree,
    (f.readLE _ _ (a.of_sub (by omega) (by omega))).trans h.layer⟩

def inner (r : R) (sp off : Nat) :=
  [(sp-1024,sp+r.frame-8),(Arena.base+off,cursor+8)]

def callWrites (r : R) (sp d off : Nat) := (d,d+r.n) :: inner r sp off

def safeArea (r : R) (sp off : Nat) :=
  [(sp-1024,sp),(sp+r.aa,sp+r.acc+208),(Arena.base+off,cursor+8)]

theorem Book.step (h : Book r z m) (l : Layout r) (k : Slots r) (lo : bssEnd+1024 ≤ z.sp)
    (f : MemFrame m m1 (safeArea r z.sp off)) : Book r z m1 := by
  have bk := (k.keep z.sp).2.2.2.2.2
  have a := l.above
  have b := l.between
  have bot : cursor+8 ≤ bssEnd := by decide
  have edge := l.room
  obtain ⟨hs,_,ht,hl,hd⟩ := bk
  simp [rowWrites,laneWrites] at hs ht hl hd
  refine h.pass f ?_ ?_ ?_ ?_ <;> simp [safeArea] <;> intros <;> omega

theorem Book.rows (h : Book r z m) (k : Slots r) (f : MemFrame m m1 (rowWrites r z.sp)) : Book r z m1 := by
  obtain ⟨hs,_,ht,hl,hd⟩ := (k.keep z.sp).2.2.2.2.2
  exact h.pass f hd ht hl hs

def Before (r : R) : Prop :=
  ∀ (s : State) (z : Args), bssEnd+1024 ≤ z.sp → z.d < 2^47 → z.sig < 2^47 →
    z.hp < 2^32 → r.sigLen z.hp < 2^47 →
    let m := preMem r s z
    MemFrame s.mem m [(z.sp-8,z.sp+r.frame-8)] ∧ slots s m (z.sp+r.acc+208) pushes ∧
      Book r z m ∧ m.readLE (z.sp-8) 8 = r.digit

macro "r_before " v:term : tactic => `(tactic| (
  intro s z lo hd hs hp hl m
  let f0 := spill_frame s (z.sp+($v:term).acc+208) pushes
  have f : MemFrame (spill s (z.sp+($v:term).acc+208) pushes) m [(z.sp-8,z.sp+144)] := by
    dsimp [m,preMem,$v:term]
    repeat' first | apply MemFrame.refl | refine memFrame_write_in ?_ _ _ _ (by simp <;> intros <;> omega)
  refine ⟨f0.trans f ?_,(spill_ok _ _ _).frame f ?_,⟨?_,?_,?_,?_⟩,?_⟩
  · simp [R.frame,$v:term,pushes] <;> intros <;> omega
  · simp [$v:term,pushes]
  all_goals try (intro nz;simp [$v:term] at nz)
  all_goals
    simp only [R.sigLen,R.count,$v:term] at hl
    simp [m,preMem,$v:term,R.sigLen,R.count]
    repeat' first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    try rw [Nat.mod_eq_of_lt (by omega)]))

theorem before16 : Before v16 := by r_before v16
theorem before24 : Before v24 := by r_before v24
theorem before32 : Before v32 := by r_before v32

end Recovery
end HarnessX86.Process
