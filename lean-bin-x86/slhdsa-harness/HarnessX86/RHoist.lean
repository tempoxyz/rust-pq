import HarnessX86.RBegin
import HarnessX86.RInputs
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}
variable {ptr : Nat} {ds : List Nat} {pk sig msg : Bytes}

def beforeSeed (r : R) (sp : Nat) :=
  [(sp-296,sp),(sp+r.aa,sp+r.aa+28),(sp+r.kp,sp+r.kp+4),(sp+r.acc,sp+r.acc+208)]

structure Distinct (r : R) : Prop where
  sig : r.seedR = 12 ∨ r.seedR = 15
  book : ∀ sp, Outside (sp+r.d) 8 (beforeSeed r sp) ∧ Outside (sp+r.ht) 4 (beforeSeed r sp) ∧
    Outside (sp+r.len) 8 (beforeSeed r sp) ∧ (r.n=24 → Outside (sp+48) 8 (beforeSeed r sp))

structure Hoisted (r : R) (z : Args) (m m1 : Memory) (ptr : Nat) : Prop where
  pre : Constants r z m1
  digits : m1.readLE (z.sp+r.dp) 8 = ptr
  len : m1.readLE (z.sp+r.dlen) 8 = r.count
  blocks : m1.readLE (z.sp+r.safe) 8 = r.count+z.hp
  kp : m1.readLE (z.sp+r.kp) 4 = z.kp
  book : Book r z m1
  frame : MemFrame m m1 [(z.sp,z.sp+r.aa)]

def HoistOK (r : R) : Prop := ∀ (m : Memory) (z : Args) (ptr : Nat), ptr < 2^47 → z.hp ≤ 9 →
    Book r z m → m.readLE (z.sp+r.kp) 4 = z.kp → Hoisted r z m (hoist r z m ptr) ptr

macro "r_hoist " v:term : tactic => `(tactic| (
  intro m z ptr hp hh b k
  have a : revBytesNat 4 z.layer < 256^4 := rev_bound _ _
  have t : revBytesNat 8 z.tree < 256^8 := rev_bound _ _
  have n : revBytesNat 4 z.kp < 256^4 := rev_bound _ _
  obtain ⟨d,h,l,s⟩ := b
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,⟨?_,?_,?_,?_⟩,?_⟩
  case refine_12 =>
    simp only [hoist,$v:term]
    repeat' first | apply MemFrame.refl | refine memFrame_write_in ?_ _ _ _ (by simp <;> intros <;> omega)
  all_goals try (intro h24;specialize s h24;simp [$v:term] at h24)
  all_goals
    simp [hoist,R.count,$v:term] at d h l k ⊢
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals omega))

theorem hoist16 : HoistOK v16 := by r_hoist v16
theorem distinct16 : Distinct v16 := by
  refine ⟨by decide,?_⟩
  intro sp; simp [beforeSeed] <;> omega
theorem hoist24 : HoistOK v24 := by r_hoist v24
theorem distinct24 : Distinct v24 := by
  refine ⟨by decide,?_⟩
  intro sp; simp [beforeSeed] <;> omega
theorem hoist32 : HoistOK v32 := by r_hoist v32
theorem distinct32 : Distinct v32 := by
  refine ⟨by decide,?_⟩
  intro sp; simp [beforeSeed] <;> omega

end Recovery
end HarnessX86.Process
