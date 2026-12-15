import HarnessX86.DigitsFront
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

def InitSum (z : D) : Prop :=
  ∀ (s : State) (sp p : Nat), s.rip = BitVec.ofNat 64 z.sums → s.regs 4 = BitVec.ofNat 64 sp →
    sp%16 = 0 → sp+128 ≤ 2^47 → s.mem.accessible sp 128 true →
    s.mem.readLE (sp+16) 8 = p → s.mem.readLE (sp+24) 8 = 2*z.n →
    ReachesRet image (BitVec.ofNat 64 z.sumHead) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 0 = BitVec.ofNat 64 (2*z.n) ∧
      t.regs 1 = BitVec.ofNat 64 p ∧ t.regs 2 = 0 ∧ t.regs 5 = 0 ∧
      t.mem = moveHeader s.mem (sp+8) (sp+32) (2*z.n)

def Sum (z : D) : Prop :=
  ∀ (s : State) (p i x y c : Nat), s.rip = BitVec.ofNat 64 z.sumHead →
    s.regs 0 = BitVec.ofNat 64 (2*z.n) → s.regs 1 = BitVec.ofNat 64 p →
    s.regs 2 = BitVec.ofNat 64 i → s.regs 5 = BitVec.ofNat 64 c →
    i+2 ≤ 2*z.n → p+4*(2*z.n) ≤ 2^47 → s.mem.accessible p (4*(2*z.n)) false →
    s.mem.readLE (p+4*i) 4 = x → s.mem.readLE (p+4*i+4) 4 = y →
    x ≤ 15 → y ≤ 15 → c ≤ 960 →
    ReachesRet image (BitVec.ofNat 64 (if i+2 = 2*z.n then z.pack else z.sumHead)) s fun t =>
      t.regs 4 = s.regs 4 ∧ t.regs 0 = s.regs 0 ∧ t.regs 1 = s.regs 1 ∧
      t.regs 2 = BitVec.ofNat 64 (i+2) ∧ t.regs 5 = BitVec.ofNat 64 (c+30-x-y) ∧ t.mem = s.mem

macro "digit_init " hd:num : tactic => `(tactic| (
  intro s sp p pc r4 al top hw ptr len
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [$hd]
  refine ⟨?_,rfl⟩
  rw [show 18446744073709551616 = 256^8 by decide, readLE_div _ _ _ _ (by decide)]
  rw [show sp+8+8 = sp+16 by omega];exact congrArg _ ptr))

macro "digit_sum " hd:num " or " done:num " errors " failA:num failB:num failC:num " count " n:num " in " sz:ident : tactic => `(tactic| (
  intro s p i x y c pc h0 h1 h2 h5 len hi hr hx hy a b hc
  have ix : i+2 ≤ $n := len
  have h := h0
  change s.regs 0 = BitVec.ofNat 64 $n at h
  have x0 : s.mem.readLE (p+i*4) 4 = x := by rw [Nat.mul_comm i,hx]
  have y0 : s.mem.readLE (p+i*4+4) 4 = y := by rw [Nat.mul_comm i,hy]
  janus64_run until [$hd,$done,$failA,$failB,$failC]
  · exfalso;bv_omega
  · exfalso;bv_omega
  all_goals rw [show 2*($sz : D).n = $n from rfl]
  · rw [ite_eq_left (by omega : i+2 = $n)]
    exact ReachesRet.done rfl ⟨rfl,rfl,rfl,rfl,by simp [setRegF];bv_omega,rfl⟩
  · rw [ite_eq_right (by omega : i+2 ≠ $n)]
    exact ReachesRet.done rfl ⟨rfl,rfl,rfl,rfl,by simp [setRegF];bv_omega,rfl⟩))

theorem init16 : InitSum d16 := by digit_init 0x2098a0
theorem sum16 : Sum d16 := by
  digit_sum 0x2098a0 or 0x2098f9 errors 0x2099c8 0x2099d2 0x2099dc count 32 in d16

theorem init24 : InitSum d24 := by digit_init 0x20fc40
theorem sum24 : Sum d24 := by
  digit_sum 0x20fc40 or 0x20fc99 errors 0x20fd68 0x20fd72 0x20fd7c count 48 in d24

theorem init32 : InitSum d32 := by digit_init 0x216320
theorem sum32 : Sum d32 := by
  digit_sum 0x216320 or 0x216379 errors 0x216448 0x216452 0x21645c count 64 in d32

end Digits
end HarnessX86.Process
