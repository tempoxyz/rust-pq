import HarnessX86.FBegin
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

def SetupOK (f : F) : Prop :=
  ∀ (z : Args) (m : Memory) (ptr : Nat), Meta f z m → bssEnd+1024 ≤ z.sp → ptr < 2^47 →
    z.layer < 2^32 → z.tree < 2^64 → z.kp < 2^32 →
    let t := setupM f z m ptr
    MemFrame m t (work f z.sp) ∧ Setup f z t ptr ∧ t.readLE (z.sp-8) 8 = f.seeded ∧
      adrs t (z.sp+f.aa) = rootsAddr z

def BookOK (f : F) : Prop :=
  ∀ (z : Args) (m : Memory) (ptr : Nat), Setup f z m ptr → z.a ≤ 14 →
    let t := setM f z m
    MemFrame m t [(z.sp,z.sp+f.acc)] ∧ Book f z t ptr

macro "f_setup " v:term : tactic => `(tactic| (
  rintro z m ptr ⟨d,s,l,k,h,a⟩ lo p ly tr kp t
  refine ⟨?_,⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_,?_⟩
  · simp only [t,setupM,$v:term]
    repeat apply memFrame_write_in _ _ _ _ (by simp [work] <;> intros <;> omega)
    exact MemFrame.refl _ _
  all_goals
    try unfold adrs
    simp only [t,setupM,$v:term,Nat.add_assoc,Nat.reduceAdd] at d s l k ⊢
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)] |
      rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega)]
    all_goals try omega
    all_goals
      simp only [Nat.add_sub_add_left,Nat.sub_self,Nat.mod_eq_of_lt ly,Nat.mod_eq_of_lt tr,Nat.mod_eq_of_lt kp]
      all_goals rfl))

macro "f_book " v:term : tactic => `(tactic| (
  rintro z m ptr ⟨⟨d,s,l,k,_,a⟩,pt,ly,tr,kp⟩ ha t
  have r1 : revBytesNat 4 z.layer < 256^4 := rev_bound _ _
  have r2 : revBytesNat 8 z.tree < 256^8 := rev_bound _ _
  have r3 : revBytesNat 4 3 < 256^4 := rev_bound _ _
  have r4 : revBytesNat 4 z.kp < 256^4 := rev_bound _ _
  refine ⟨?_,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩⟩
  · simp only [t,setM,$v:term]
    repeat apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  all_goals
    simp only [t,setM,$v:term,Nat.add_assoc,Nat.reduceAdd,Spec.FORS_TREE] at d s l k pt tr ⊢
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals omega))

theorem setup16 : SetupOK f16 := by f_setup f16
theorem book16 : BookOK f16 := by f_book f16
theorem setup24 : SetupOK f24 := by f_setup f24
theorem book24 : BookOK f24 := by f_book f24
theorem setup32 : SetupOK f32 := by f_setup f32
theorem book32 : BookOK f32 := by f_book f32

end Forest
end HarnessX86.Process
