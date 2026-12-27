import HarnessX86.OGrow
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

def checkPC (q : Kind) (pad empty : Bool) :=
  if pad then q.ztest else if empty then q.cmp0 else q.cmp1

def Test (q : Kind) (pad empty : Bool) :=
  ∀ (s : State) (k cap : Nat), s.rip=BitVec.ofNat 64 (checkPC q pad empty) →
    s.regs q.ti=BitVec.ofNat 64 k → s.regs 0=BitVec.ofNat 64 cap → k≤cap → cap≤1024 →
    ReachesRet image (BitVec.ofNat 64 (if k=cap then growPC q pad else afterPC q pad)) s fun t =>
      t.regs=s.regs ∧ t.mem=s.mem

local macro "space_test " t:term " atPC " x:num y:num : tactic => `(tactic| (
  intro s k cap pc hk h0 le bd
  simp only [checkPC,growPC,afterPC,$t:term,ite_true,ite_false,Bool.false_eq_true] at pc hk ⊢
  janus64_run until [$x,$y]
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    exact ⟨rfl,rfl⟩))

theorem test32Tail : Test short false false := by space_test short atPC 0x20bcea 0x20ba05
theorem test32Empty : Test short false true := by space_test short atPC 0x20bcea 0x20ba05
theorem test32Pad (b : Bool) : Test short true b := by space_test short atPC 0x20bc36 0x20bc10

theorem test64Tail : Test long false false := by space_test long atPC 0x211eae 0x211ce3
theorem test64Empty : Test long false true := by space_test long atPC 0x211eae 0x211ce3
theorem test64Pad (b : Bool) : Test long true b := by space_test long atPC 0x211e56 0x211e30

theorem test (h : Real q) (pad empty : Bool) : Test q pad empty := by
  rcases h with rfl|rfl <;> cases pad <;> cases empty <;>
    first | exact test32Tail | exact test32Empty | exact test64Tail | exact test64Empty |
            exact test32Pad _ | exact test64Pad _

end Sha.Tail
end HarnessX86.Process
