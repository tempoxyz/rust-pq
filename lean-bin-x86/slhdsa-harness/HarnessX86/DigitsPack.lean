import HarnessX86.DigitsSpace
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

open Janus.Arm64 (revBytesNat)

abbrev D.filled (z : D) := z.pc+0x1a5
abbrev D.reserved (z : D) := z.pc+0x267

def reset (m : Memory) (sp r : Nat) :=
  (((m.writeLE (sp+8) 8 0).writeLE (sp+16) 8 4).writeLE (sp+24) 8 0).writeLE (sp-8) 8 r

def reversed (x : Nat) := revBytesNat 4 (x * 16)

def Pack (z : D) : Prop :=
  ∀ (s : State) (sp c : Nat), s.rip = BitVec.ofNat 64 z.pack →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs 5 = BitVec.ofNat 64 c → c ≤ 960 →
    8 ≤ sp → sp+128 ≤ 2^47 → s.mem.accessible (sp-8) 136 true →
    ReachesRet image 0x208990 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+8) ∧
      t.regs 5 = BitVec.ofNat 64 (reversed c) ∧
      t.regs 3 = BitVec.ofNat 64 (reversed c / 65536) ∧
      t.regs 14 = BitVec.ofNat 64 (c/256%16) ∧ t.mem = reset s.mem sp z.init3

def fill (m : Memory) (sp p c : Nat) :=
  let m := (m.writeLE p 4 (c/256%16)).writeLE (sp+24) 8 1
  let m := (m.writeLE (p+4) 4 (c/16%16)).writeLE (sp+24) 8 2
  m.writeLE (p+8) 4 (c%16)

def Fill (z : D) : Prop :=
  ∀ (s : State) (sp p c : Nat), s.rip = BitVec.ofNat 64 z.init3 →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs 5 = BitVec.ofNat 64 (reversed c) →
    s.regs 3 = BitVec.ofNat 64 (reversed c/65536) → s.regs 14 = BitVec.ofNat 64 (c/256%16) →
    c ≤ 960 → p+16 ≤ sp → sp+128 ≤ 2^47 → s.mem.accessible sp 128 true →
    s.mem.accessible p 16 true → s.mem.readLE (sp+8) 8 = 4 → s.mem.readLE (sp+16) 8 = p →
    ReachesRet image (BitVec.ofNat 64 z.filled) s fun t =>
      t.regs 4 = s.regs 4 ∧ t.regs 3 = BitVec.ofNat 64 p ∧ t.mem = fill s.mem sp p c

theorem rev_spec (x : Nat) (h : x ≤ 960) :
    reversed x < 2^32 ∧ reversed x / 1048576 % 256 = x/256%16 ∧
    reversed x / 65536 % 16 = x/16%16 ∧ reversed x / 268435456 = x%16 := by
  have e : reversed x = x%16 * 268435456 + (x/16)*65536 := by
    simp [reversed,revBytesNat]
    rw [show x*16/256 = x/16 by omega,show x/16/256 = 0 by omega]
    omega
  have a : reversed x / 1048576 = x%16*256 + x/256 := by omega
  have b : reversed x / 65536 = x%16*4096 + x/16 := by omega
  have d : reversed x / 268435456 = x%16 := by omega
  rw [a,b,d, Nat.mul_comm (x%16) 256,Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : x/256 < 256),Nat.mod_eq_of_lt (by omega : x/256 < 16),
      show x%16*4096 = 16*(x%16*256) by omega,Nat.mul_add_mod]
  omega

macro "dig_pack" : tactic => `(tactic| (
  intro s sp c pc h4 h5 hc lo hi hw
  janus64_run until [0x208990]
  rw [show c % 4294967296 * 16 % 4294967296 = c*16 by omega]
  obtain ⟨lt,a,_,_⟩ := rev_spec c hc
  refine ⟨by bv_omega,by bv_omega,?_,?_,?_,rfl⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    try rw [← show reversed c = revBytesNat 4 (c*16) from rfl]
    simp only [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (by omega : reversed c < 2^64),
      Nat.reducePow,Nat.mod_eq_of_lt (by omega : reversed c/1048576 < 18446744073709551616),a,
      Nat.mod_eq_of_lt (by omega : c/256%16 < 4294967296),
      Nat.mod_eq_of_lt (by omega : c/256%16 < 18446744073709551616)]
))

macro "dig_fill " done:num : tactic => `(tactic| (
  intro s sp p c pc h4 h5 h3 h14 hc lo hi hw hp h8 h16
  janus64_run until [$done]
  obtain ⟨lt,_,a,b⟩ := rev_spec c hc
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,
    Nat.reducePow,a,Nat.mod_eq_of_lt (by omega : reversed c < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : reversed c < 4294967296),b]
  rw [show c/256%16%4294967296=c/256%16 by omega,
    show c/16%16%4294967296=c/16%16 by omega,show c%16%4294967296=c%16 by omega]
  rfl))

theorem pack16 : Pack d16 := by dig_pack
theorem fill16 : Fill d16 := by dig_fill 0x209975

theorem pack24 : Pack d24 := by dig_pack
theorem fill24 : Fill d24 := by dig_fill 0x20fd15

theorem pack32 : Pack d32 := by dig_pack
theorem fill32 : Fill d32 := by dig_fill 0x2163f5

end Digits
end HarnessX86.Process
