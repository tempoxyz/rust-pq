import HarnessX86.DigitsEntry
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Digits
open Arena
variable {z : D} {s t u : State} {m m1 : Memory} {sp d a n ret ptr cap off i k : Nat} {ds : List Nat} {xs : Bytes}

def Test (z : D) : Prop :=
  ∀ (s : State) (sp i cap : Nat), s.rip = BitVec.ofNat 64 z.test →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs 13 = BitVec.ofNat 64 i →
    8 ≤ sp → sp+128 ≤ 2^47 → i ≤ cap → cap ≤ 128 →
    s.mem.readLE (sp+8) 8 = cap → s.mem.accessible (sp-8) 136 true →
    ReachesRet image (BitVec.ofNat 64 (if i=cap then 0x208990 else z.save)) s fun t =>
      saved s t ∧ t.regs 0 = s.regs 0 ∧
      (if i=cap then t.regs 4 = BitVec.ofNat 64 (sp-8) ∧
        t.regs 7 = BitVec.ofNat 64 (sp+8) ∧ t.mem = s.mem.writeLE (sp-8) 8 z.resume
       else t.regs 4 = s.regs 4 ∧ t.mem = s.mem)

def Resume (z : D) : Prop :=
  ∀ (s : State) (sp p : Nat), s.rip = BitVec.ofNat 64 z.resume →
    s.regs 4 = BitVec.ofNat 64 sp → sp+128 ≤ 2^47 → s.mem.accessible sp 128 true →
    s.mem.readLE (sp+16) 8 = p →
    ReachesRet image (BitVec.ofNat 64 z.save) s fun t =>
      saved s t ∧ t.regs 4 = s.regs 4 ∧ t.regs 0 = BitVec.ofNat 64 p ∧ t.mem = s.mem

def Remain (s t : State) : Prop :=
  t.regs 4 = s.regs 4 ∧ t.regs 5 = s.regs 5 ∧ t.regs 12 = s.regs 12 ∧
  t.regs 14 = s.regs 14 ∧ t.regs 15 = s.regs 15

def Save (z : D) : Prop :=
  ∀ (s : State) (sp p i x : Nat), s.rip = BitVec.ofNat 64 z.save →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs 0 = BitVec.ofNat 64 p →
    s.regs 13 = BitVec.ofNat 64 i → s.regs 3 = BitVec.ofNat 64 x →
    x < 2^32 → i < 2*z.n → p+4*(i+1) ≤ sp → sp+128 ≤ 2^47 →
    s.mem.accessible sp 128 true → s.mem.accessible (p+4*i) 4 true →
    ReachesRet image (BitVec.ofNat 64 (if i+1=2*z.n then z.sums else z.read)) s fun t =>
      Remain s t ∧ t.regs 0 = s.regs 0 ∧ t.regs 13 = BitVec.ofNat 64 (i+1) ∧
      t.mem = pushWord s.mem (sp+8) p i (x%16)

macro "dig_test " save:num : tactic => `(tactic| (
  intro s sp i cap pc h4 hi lo up le cb read hw
  janus64_run until [0x208990,$save]
  · simp only [ite_eq_left (by omega : i=cap)]
    refine ReachesRet.done rfl ⟨by simp [saved,setRegF],rfl,by simp [setRegF];bv_omega,by simp [setRegF];bv_omega,rfl⟩
  · simp only [ite_eq_right (by omega : i≠cap)]
    exact ReachesRet.done rfl ⟨by simp [saved],rfl,rfl,rfl⟩))

macro "dig_resume " save:num : tactic => `(tactic| (
  intro s sp p pc h4 hi hw rd
  janus64_run until [$save]
  all_goals simp [saved,setRegF]))

macro "dig_save " hd:num " or " done:num " count " count:num " with " sz:ident : tactic => `(tactic| (
  intro s sp p i x pc h4 h0 h13 h3 hx hi po up hw hp
  have hi' : i < $count := hi
  janus64_run until [$hd,$done]
  all_goals rw [show 2*($sz : D).n = $count from rfl]
  · rw [ite_eq_left (by omega : i+1 = $count)]
    refine ReachesRet.done rfl ⟨by simp [Remain,setRegF],rfl,rfl,?_⟩
    simp [pushWord,Nat.add_assoc,Nat.mul_comm i,Nat.mod_eq_of_lt (by omega : x%16 < 4294967296)]
  · rw [ite_eq_right (by omega : i+1 ≠ $count)]
    refine ReachesRet.done rfl ⟨by simp [Remain,setRegF],rfl,rfl,?_⟩
    simp [pushWord,Nat.add_assoc,Nat.mul_comm i,Nat.mod_eq_of_lt (by omega : x%16 < 4294967296)]))

theorem test16 : Test d16 := by dig_test 0x209833
theorem resumed16 : Resume d16 := by dig_resume 0x209833
theorem save16 : Save d16 := by dig_save 0x209848 or 0x209880 count 32 with d16

theorem test24 : Test d24 := by dig_test 0x20fbd3
theorem resumed24 : Resume d24 := by dig_resume 0x20fbd3
theorem save24 : Save d24 := by dig_save 0x20fbe8 or 0x20fc20 count 48 with d24

theorem test32 : Test d32 := by dig_test 0x2162b3
theorem resumed32 : Resume d32 := by dig_resume 0x2162b3
theorem save32 : Save d32 := by dig_save 0x2162c8 or 0x216300 count 64 with d32

end Digits
end HarnessX86.Process
