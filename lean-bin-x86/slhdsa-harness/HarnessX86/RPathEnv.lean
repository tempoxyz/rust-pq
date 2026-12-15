import HarnessX86.RLevel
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

def treeAdr (z : Args) := z.address.setTypeAndClear Spec.TREE

theorem nodeFacts (g : WalkLayout r) (e : Space r z m) (hi : i < 9) (hj : j < 2^32)
    (hm : m1 = nodeM r z m i j) :
    MemFrame m m1 [(z.sp-8,z.sp),(z.sp+r.node,z.sp+r.node+28)] ∧ m1.readLE (z.sp-8) 8 = r.after ∧
    adrs m1 (z.sp+r.node) = {treeAdr z with word2 := i+1,word3 := j/2} := by
  have lo := e.lo
  have hl := e.layer
  have ht := e.tree
  have u := g.after
  rw [hm];unfold nodeM
  refine ⟨?_,?_,?_⟩
  · repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  · rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · unfold adrs
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)] |
      rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega)]
    rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt (by omega : i+1<256^4),
      Nat.mod_eq_of_lt (by omega : j/2<256^4)]
    simp only [Nat.add_sub_add_left,Nat.sub_self]
    rfl

structure PathEnv (r : R) (z : Args) (m : Memory) : Prop where
  space : Space r z m
  pts : Pts r z m
  d : m.readLE (z.sp+r.d) 8 = z.d
  len : m.readLE (z.sp+r.len) 8 = r.sigLen z.hp
  sigLoc : r.n=24 → m.readLE (z.sp+48) 8 = z.sig+1224
  sep : z.sig+r.sigLen z.hp ≤ z.sp-1024 ∨ z.sp+r.frame+20 ≤ z.sig
  read : m.accessible z.sig (r.sigLen z.hp) false
  top : z.sig+r.sigLen z.hp ≤ 2^47
  limit : z.hp ≤ 9

theorem trailFits (l : Layout r) (f : MemFrame m m1 (trail r sp)) :
    MemFrame m m1 (stackPart r sp) := by
  have a := l.tmp
  have b := l.between
  have c := l.above
  exact f.mono (by simp [trail,stackPart];intros;omega)

theorem PathEnv.pass (h : PathEnv r z m) (l : Layout r) (g : WalkLayout r)
    (f : MemFrame m m1 (trail r z.sp)) (hr : m1.regions = m.regions) : PathEnv r z m1 := by
  have ff := trailFits l f
  obtain ⟨d,b,c⟩ := g.dis z.sp
  exact ⟨h.space.inner (innerStack (off:=0) ff) hr,h.pts.pass ff (by simp [stackPart,R.frame];omega),
    (f.readLE _ _ d).trans h.d,(f.readLE _ _ b).trans h.len,fun h24 =>
      (f.readLE _ _ (c h24).1).trans (h.sigLoc h24),h.sep,(f.accessible _ _ _).trans h.read,h.top,h.limit⟩

theorem PathEnv.other (_e : PathEnv r z m) (hi : i < z.hp) :
    sibling r z i+r.n ≤ z.sig+r.sigLen z.hp := by
  have a := Nat.mul_le_mul_right r.n hi
  simp only [R.sigLen,sibling,Nat.add_mul]
  rw [Nat.succ_mul] at a
  omega

theorem PathEnv.slice (e : PathEnv r z m) (hi : i < z.hp) : Hash.Slice m z.sp (sibling r z i) r.n := by
  have h := e.other hi
  have t := e.top
  have b := e.sep
  have a : z.sig ≤ sibling r z i := by unfold sibling;omega
  exact ⟨by omega,by omega,accessible_mono _ e.read a h⟩

theorem chooseSlice {x y : Nat} (u : Hash.Slice m sp x n) (v : Hash.Slice m sp y n) :
    Hash.Slice m sp (paired j x y) n := by unfold paired;split <;> assumption

end Recovery
end HarnessX86.Process
