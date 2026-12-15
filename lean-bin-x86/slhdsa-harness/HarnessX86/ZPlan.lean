import HarnessX86.ZCut
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg
open Arena
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}

/-- Smaller footprint than the whole stack: all four live values must
survive both the loads of the tree index and the final leaf mask. -/
def cutArea (v : Z) (sp : Nat) :=
  [(sp+v.s.a,sp+v.s.a+8),(sp+v.s.k,sp+v.s.k+8),(sp+v.s.hp,sp+v.s.hp+8),
    (sp+v.s.len,sp+v.s.len+8),(sp+v.s.md,sp+v.s.md+8)]

structure Plan (v : Z) (m : Memory) (sp ptr a k h md : Nat) : Prop where
  high : m.readLE (sp+v.s.hp) 8=h
  src : m.readLE (sp+v.s.md) 8=ptr
  treeCount : m.readLE (sp+v.s.k) 8=k
  len : m.readLE (sp+v.s.len) 8=md
  level : v.n=16 → m.readLE (sp+v.s.a) 8=a

def Cut (v : Z) : Prop :=
  ∀ (m : Memory) (sp ptr a k h md : Nat), ptr<2^47 → a≤14 → k≤35 → h≤9 → md≤64 →
    let m' := cutMem v m sp ptr a k h md
    MemFrame m m' (cutArea v sp) ∧ Plan v m' sp ptr a k h md

macro "z_cut" : tactic => `(tactic| (
  intro m sp ptr a k h md hi ha hk hh hm
  simp [cutMem]
  refine ⟨?_,?_⟩
  · repeat apply memFrame_write_in _ _ _ _ (by simp [cutArea] <;> intros <;> omega)
    exact MemFrame.refl _ _
  · constructor <;> (try simp) <;> (try intro)
    all_goals repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals omega))

theorem cut16 : Cut z16 := by z_cut
theorem cut24 : Cut z24 := by z_cut
theorem cut32 : Cut z32 := by z_cut

def parseA (v : Z) (sp : Nat) := (sp+v.s.shift,sp+v.s.shift+16)::cutArea v sp

structure Reserved (v : Z) : Prop where
  stack : ∀ sp a n, (a+n≤sp ∨ sp+v.s.save≤a) → Outside a n (parseA v sp)
  key : ∀ sp, Outside (sp+v.s.sk) v.n (parseA v sp) ∧ Outside (sp+v.s.r) v.n (parseA v sp) ∧
    Outside (sp+v.s.par) 8 (parseA v sp) ∧ Outside (sp+v.s.out) 8 (parseA v sp)
  own : ∀ sp, Outside (sp+v.s.shift) 16 (cutArea v sp)
  b : v.s.hp+8≤v.s.shift ∧ v.s.md+8≤v.s.shift ∧ v.s.k+8≤v.s.shift ∧
    v.s.a+8≤v.s.shift ∧ v.s.len+8≤v.s.shift

macro "z_reserve" : tactic => `(tactic| (
  refine ⟨?_,?_,?_,by decide⟩
  all_goals intros; simp [parseA,cutArea,Z.s,SignHT.H.s,SignHT.H.c] at * <;> omega))

theorem reserved16 : Reserved z16 := by z_reserve
theorem reserved24 : Reserved z24 := by z_reserve
theorem reserved32 : Reserved z32 := by z_reserve

end PrfMsg
end HarnessX86.Process
