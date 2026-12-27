import HarnessX86.ZParse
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

def duplicate (v : Z) (m : Memory) (sp : Nat) :=
  let x := sp+v.s.ad
  let y := sp+v.s.ad2
  let u := m.writeLE (y+16) 4 (m.readLE (x+16) 4)
  let u := u.writeLE (y+20) 8 (m.readLE (x+20) 8)
  let u := u.writeLE (y+28) 4 (m.readLE (x+28) 4)
  (u.writeLE y 8 (m.readLE x 8)).writeLE (y+8) 8 (m.readLE (x+8) 8)

def Duplicate (v : Z) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 v.copyPC → s.regs 4=BitVec.ofNat 64 sp →
    sp+v.s.save≤2^47 → s.mem.accessible sp v.s.save true →
    ReachesRet image (BitVec.ofNat 64 v.digitsPC) s fun t =>
      saved s t ∧ t.regs 4=s.regs 4 ∧ t.regs 9=s.regs 9 ∧ t.mem=duplicate v s.mem sp

theorem wordMod (m : Memory) (a : Nat) :
    m.readLE a 4 % 4294967296=m.readLE a 4 := Nat.mod_eq_of_lt (readLE_lt m a 4)

macro "prf_duplicate " dst:num : tactic => `(tactic| (
  intro s sp pc h4 top wr
  simp at top wr
  janus64_run until [$dst]
  all_goals try apply ReachesRet.done rfl
  all_goals refine ⟨by simp [saved,setRegF],rfl,rfl,?_⟩
  all_goals simp only [wordMod];rfl))

theorem duplicate16 : Duplicate z16 := by prf_duplicate 0x21965c
theorem duplicate24 : Duplicate z24 := by prf_duplicate 0x21d0fb
theorem duplicate32 : Duplicate z32 := by prf_duplicate 0x2209fb
end PrfMsg
end HarnessX86.Process
