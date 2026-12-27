import HarnessX86.ESeedRun
import HarnessX86.EFeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Seed
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open W32 (swaps swaps_zero swaps_join swap_four swap_one)
variable {p b : Nat} {pk : Bytes}

def regs218c20 (t : State) (v : List Spec.SHA256.Word) :=
  t.regs 5=BitVec.setWidth 64 v[0]! ∧
  t.regs 11=BitVec.setWidth 64 v[1]! ∧
  t.regs 3=BitVec.setWidth 64 v[2]! ∧
  t.regs 9=BitVec.setWidth 64 v[3]! ∧
  t.regs 6=BitVec.setWidth 64 v[4]! ∧
  t.regs 15=BitVec.setWidth 64 v[5]! ∧
  t.regs 2=BitVec.setWidth 64 v[6]! ∧
  t.regs 0=BitVec.setWidth 64 v[7]!

theorem plus218c20 (s : State) (z : W32.Vector) (pc : s.rip=0x218d4f#64)
    (g : mirrors rd218cb0 s) (cur : W32.inRegs rd218cb0 s z) :
    ReachesRet image 0x218d83 s fun t =>
      t.regs 4=s.regs 4 ∧ t.mem=s.mem ∧
      t.regs 7=BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs 7)-1#32) ∧
      stable [1,14] s t ∧
      regs218c20 t (W32.feed Spec.SHA256.H0 z) := by
  rcases z with ⟨a,b,c,d,e,f,g',h⟩
  simp only [W32.inRegs,rd218cb0] at cur
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh⟩ := cur
  have x11 := (g 11 8 (by decide)).trans rb
  have x15 := (g 15 10 (by decide)).trans rf
  janus64_run until [0x218d83]
  refine ⟨by simp [stable,setRegF],?_⟩
  all_goals simp (config := {decide := true}) only [setRegF,ite_false,ite_true,regs218c20,BitVec.setWidth_eq,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  all_goals rw [feed_iv]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def regs206030 (t : State) (v : List Spec.SHA256.Word) :=
  t.regs 13=BitVec.setWidth 64 v[0]! ∧
  t.regs 5=BitVec.setWidth 64 v[1]! ∧
  t.regs 3=BitVec.setWidth 64 v[2]! ∧
  t.regs 14=BitVec.setWidth 64 v[3]! ∧
  t.regs 11=BitVec.setWidth 64 v[4]! ∧
  t.regs 15=BitVec.setWidth 64 v[5]! ∧
  t.regs 10=BitVec.setWidth 64 v[6]! ∧
  t.regs 8=BitVec.setWidth 64 v[7]!

theorem plus206030 (s : State) (z : W32.Vector) (pc : s.rip=0x20614f#64)
    (g : mirrors rd2060c0 s) (cur : W32.inRegs rd2060c0 s z) :
    ReachesRet image 0x206185 s fun t =>
      t.regs 4=s.regs 4 ∧ t.mem=s.mem ∧
      stable [9,12] s t ∧
      regs206030 t (W32.feed Spec.SHA256.H0 z) := by
  rcases z with ⟨a,b,c,d,e,f,g',h⟩
  simp only [W32.inRegs,rd2060c0] at cur
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh⟩ := cur
  have x5 := (g 5 2 (by decide)).trans rb
  have x15 := (g 15 6 (by decide)).trans rf
  janus64_run until [0x206185]
  refine ⟨by simp [stable,setRegF],?_⟩
  all_goals simp (config := {decide := true}) only [setRegF,ite_false,ite_true,regs206030,BitVec.setWidth_eq,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  all_goals rw [feed_iv]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def regs225922 (t : State) (v : List Spec.SHA256.Word) :=
  t.regs 11=BitVec.setWidth 64 v[0]! ∧
  t.regs 5=BitVec.setWidth 64 v[1]! ∧
  t.regs 13=BitVec.setWidth 64 v[2]! ∧
  t.regs 10=BitVec.setWidth 64 v[3]! ∧
  t.regs 8=BitVec.setWidth 64 v[4]! ∧
  t.regs 9=BitVec.setWidth 64 v[5]! ∧
  t.regs 6=BitVec.setWidth 64 v[6]! ∧
  t.regs 7=BitVec.setWidth 64 v[7]!

theorem plus225922 (s : State) (z : W32.Vector) (pc : s.rip=0x225a3c#64)
    (g : mirrors rd2259a9 s) (cur : W32.inRegs rd2259a9 s z) :
    ReachesRet image 0x225a71 s fun t =>
      t.regs 4=s.regs 4 ∧ t.mem=s.mem ∧
      stable [2,14,15] s t ∧
      regs225922 t (W32.feed Spec.SHA256.H0 z) := by
  rcases z with ⟨a,b,c,d,e,f,g',h⟩
  simp only [W32.inRegs,rd2259a9] at cur
  obtain ⟨ra,rb,rc,rd,re,rf,rg,rh⟩ := cur
  have x5 := (g 5 12 (by decide)).trans rb
  have x9 := (g 9 0 (by decide)).trans rf
  janus64_run until [0x225a71]
  refine ⟨by simp [stable,setRegF],?_⟩
  all_goals simp (config := {decide := true}) only [setRegF,ite_false,ite_true,regs225922,BitVec.setWidth_eq,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  all_goals rw [feed_iv]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Sha.Seed
end HarnessX86.Process
