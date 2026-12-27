import HarnessX86.OInit
import HarnessX86.ORequest32
import HarnessX86.ORequest64
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tail
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Buffer
variable {q : Kind} {z : Job} {t0 : State} {extra pos : Nat}

theorem requests (h : Real q) : Request q ∧ Copy q ∧ Close q := by
  rcases h with rfl|rfl
  · exact ⟨request32,copy32,close32⟩
  · exact ⟨request64,copy64,close64⟩

def spill (q : Kind) (z : Job) (a b : Nat) :=
  if q.b=64 then [(z.sp+a,z.sp+a+8),(z.sp+b,z.sp+b+8)] else []

structure Track (q : Kind) (z : Job) (t0 : State) (m : Memory) : Prop where
  bk : backup q z t0 m
  sum : tally q z m z.used
  src : midMem q z m

theorem Track.pass (h : Real q) (e : Space q z m) (b : Track q z t0 m) (f : MemFrame m m1 (side q z)) :
    Track q z t0 m1 := by
  have lo := e.lo
  have top := Buffer.floor.2.1
  refine ⟨backup.pass h b.bk e f,tally.pass h b.sum e f,fun w => ?_⟩
  have d : q.v=104 := by rcases h with rfl|rfl <;> simp [short,long] at w ⊢
  exact ⟨(f.readLE _ _ (by simp [side,Kind.d,d,w];omega)).trans (b.src w).1,
    (f.readLE _ _ (by simp [side,Kind.d,d,w];omega)).trans (b.src w).2⟩

theorem part_ok (h : Real q) (e : Space q z m)
    (b : data q z m 1 0 z.origin [] 0) (bk : backup q z t0 m) (sum : tally q z m z.used) :
    let t := partM q z m
    MemFrame m t (footprint q z) ∧ Track q z t0 t ∧ data q z t 1 0 z.origin [] 0 := by
  intro t
  have u := e.countOk
  have c := e.headroom
  have a : z.endPtr<256^8 := by unfold Job.endPtr;omega
  have v := e.numbers
  have n : z.rem<256^8 := by unfold Job.rem;omega
  have f : MemFrame m t (spill q z 64 24) := by
    rcases h with rfl|rfl
    · dsimp [t,partM,short]
      iterate 2 apply memFrame_write_in _ _ _ _ (by simp [spill] <;> intros <;> omega)
      exact MemFrame.refl _ _
    · exact MemFrame.refl _ _
  refine ⟨f.mono ?_,⟨?_,?_,?_⟩,keepStack b e f ?_ ?_⟩
  · rcases h with rfl|rfl <;> simp [footprint,spill,Kind.d,short,long] <;> intros <;> omega
  · refine ⟨(f.readLE _ _ ?_).trans bk.1,fun w => ⟨(f.readLE _ _ ?_).trans (bk.2 w).1,
      (f.readLE _ _ ?_).trans (bk.2 w).2.1,(f.readLE _ _ ?_).trans (bk.2 w).2.2⟩⟩
    all_goals rcases h with rfl|rfl <;> simp [Kind.pre,spill,short,long]
  · exact fun w => (f.readLE _ _ (by simp [spill,w])).trans (sum w)
  · intro w
    simp (disch:=omega) [t,partM,w,readLE_writeLE_self,readLE_writeLE_disjoint,
      Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt n]
  all_goals rcases h with rfl|rfl <;> simp [Kind.d,spill,short,long] <;> omega

theorem second_ok (h : Real q) (e : Space q z m)
    (b : data q z m ptr cap off [] z.rem) (bk : Track q z t0 m) :
    let t := secondM q z m ptr
    MemFrame m t (footprint q z) ∧ Track q z t0 t ∧ secondMem q z t ptr ∧ data q z t ptr cap off [] z.rem := by
  intro t
  have a : ptr<256^8 := by have := b.vec.addr;omega
  have f : MemFrame m t (spill q z 48 16) := by
    rcases h with rfl|rfl
    · dsimp [t,secondM,short]
      iterate 2 apply memFrame_write_in _ _ _ _ (by simp [spill] <;> intros <;> omega)
      exact MemFrame.refl _ _
    · exact MemFrame.refl _ _
  refine ⟨f.mono ?_,⟨?_,?_,?_⟩,?_,keepStack b e f ?_ ?_⟩
  · rcases h with rfl|rfl <;> simp [footprint,spill,Kind.d,short,long] <;> intros <;> omega
  · refine ⟨(f.readLE _ _ ?_).trans bk.bk.1,fun w => ⟨(f.readLE _ _ ?_).trans (bk.bk.2 w).1,
      (f.readLE _ _ ?_).trans (bk.bk.2 w).2.1,(f.readLE _ _ ?_).trans (bk.bk.2 w).2.2⟩⟩
    all_goals rcases h with rfl|rfl <;> simp [Kind.pre,spill,short,long]
  · exact fun w => (f.readLE _ _ (by simp [spill,w])).trans (bk.sum w)
  · exact fun w => ⟨(f.readLE _ _ (by simp [spill,w])).trans (bk.src w).1,
      (f.readLE _ _ (by simp [spill,w])).trans (bk.src w).2⟩
  · unfold secondMem
    split <;> rename_i w
    · simp (disch:=omega) [t,secondM,w,readLE_writeLE_self,readLE_writeLE_disjoint,Nat.mod_eq_of_lt a]
    · trivial
  all_goals rcases h with rfl|rfl <;> simp [Kind.d,spill,short,long] <;> omega

end Sha.Tail
end HarnessX86.Process
