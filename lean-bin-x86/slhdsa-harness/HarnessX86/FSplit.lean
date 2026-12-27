import HarnessX86.FScope
import HarnessX86.RBranch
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

def choose (left right : Lane) (i : Nat) : Lane := if i%2=0 then left else right

def Split (f : F) (left right : Lane) : Prop :=
  ∀ (s : State) (sp h j : Nat), s.rip = BitVec.ofNat 64 f.load → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs f.hreg = BitVec.ofNat 64 h → s.regs 15 = BitVec.ofNat 64 j →
    h < 14 → j < 2^32 → sp%16=0 → sp+f.aa+208 ≤ 2^47 → s.mem.accessible sp (f.aa+208) true →
    ReachesRet image (BitVec.ofNat 64 (choose left right j).one.head) s fun t =>
      t.regs 3 = s.regs 3 ∧ t.regs 4 = s.regs 4 ∧ t.regs 5 = s.regs 5 ∧
      t.regs 12 = s.regs 12 ∧ t.regs 13 = s.regs 13 ∧
      t.regs 14 = BitVec.ofNat 64 (j/2) ∧ t.regs 15 = 0 ∧ t.regs 0 = 0 ∧
      t.mem = zeroBlocks (s.mem.writeLE (sp+8) 8 (h+1)) (sp+f.aa) 13

macro "f_split " v:term " to " ev:num od:num : tactic => `(tactic| (
  intro s sp h j pc h4 hx h15 hi hj hal up hw
  simp only [$v:term,Nat.add_assoc,Nat.reduceAdd] at hx up hw
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [$ev,$od]
  all_goals
    rename_i par
    simp only [Recovery.testEven] at par
    simp only [choose,par,ite_true,ite_false]
    refine ReachesRet.done rfl ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,?_⟩
    · simp [setRegF]; exact Recovery.half _ hj
    · rfl))

theorem split16 : Split f16 f16L f16R := by f_split f16 to 0x21b31d 0x21b3fd
theorem split24 : Split f24 f24L f24R := by f_split f24 to 0x21e93d 0x21ea1d
theorem split32 : Split f32 f32L f32R := by f_split f32 to 0x22221d 0x2222fd

end Forest
end HarnessX86.Process
