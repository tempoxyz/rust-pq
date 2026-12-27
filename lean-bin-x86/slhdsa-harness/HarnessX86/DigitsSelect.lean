import HarnessX86.DigitsPack
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Digits
open Arena
variable {z : D} {s t u : State} {m m1 : Memory} {sp d a n ret ptr cap off i k : Nat} {ds : List Nat} {xs : Bytes}
variable {origin last old : Nat}

def Select (z : D) : Prop :=
  ∀ (s : State) (sp len cap : Nat), s.rip = BitVec.ofNat 64 z.filled →
    s.regs 4 = BitVec.ofNat 64 sp → 8 ≤ sp → sp+128 ≤ 2^47 → len ≤ cap → cap ≤ 128 →
    s.mem.accessible (sp-8) 136 true → s.mem.readLE (sp+32) 8 = cap → s.mem.readLE (sp+48) 8 = len →
    ReachesRet image (BitVec.ofNat 64 (if len+3 ≤ cap then z.merge else 0x208a00)) s fun t =>
      t.regs 3 = s.regs 3 ∧ t.regs 6 = BitVec.ofNat 64 len ∧
      (if len+3 ≤ cap then t.regs 4 = s.regs 4 ∧ t.mem = s.mem
       else t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+32) ∧
         t.regs 2 = 3 ∧ t.regs 1 = 4 ∧ t.regs 8 = 4 ∧ t.mem = s.mem.writeLE (sp-8) 8 z.reserved)

def Reload (z : D) : Prop :=
  ∀ (s : State) (sp len : Nat), s.rip = BitVec.ofNat 64 z.reserved →
    s.regs 4 = BitVec.ofNat 64 sp → sp+128 ≤ 2^47 → s.mem.accessible sp 128 true →
    s.mem.readLE (sp+48) 8 = len →
    ReachesRet image (BitVec.ofNat 64 z.merge) s fun t =>
      t.regs 3 = s.regs 3 ∧ t.regs 6 = BitVec.ofNat 64 len ∧ t.regs 4 = s.regs 4 ∧ t.mem = s.mem

macro "dig_select " joinPC:num : tactic => `(tactic| (
  intro s sp len cap pc h4 lo hi le bd hw hc hl
  janus64_run until [$joinPC,0x208a00]
  · simp only [ite_eq_right (by bv_omega : ¬len+3 ≤ cap)]
    exact ReachesRet.done rfl ⟨rfl,rfl,by simp [setRegF];bv_omega,by simp [setRegF];bv_omega,rfl,rfl,rfl,rfl⟩
  · simp only [ite_eq_left (by bv_omega : len+3 ≤ cap)]
    exact ReachesRet.done rfl ⟨rfl,rfl,rfl,rfl⟩))

macro "dig_reload " joinPC:num : tactic => `(tactic| (
  intro s sp len pc h4 hi hw hl
  janus64_run until [$joinPC]))

theorem select16 : Select d16 := by dig_select 0x20998c
theorem reload16 : Reload d16 := by dig_reload 0x20998c

theorem select24 : Select d24 := by dig_select 0x20fd2c
theorem reload24 : Reload d24 := by dig_reload 0x20fd2c

theorem select32 : Select d32 := by dig_select 0x21640c
theorem reload32 : Reload d32 := by dig_reload 0x21640c

end Digits
end HarnessX86.Process
