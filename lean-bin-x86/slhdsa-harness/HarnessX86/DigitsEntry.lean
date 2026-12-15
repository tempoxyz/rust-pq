import HarnessX86.DigitsSpec
import HarnessX86.GrowWords
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Digits
open Arena
variable {z : D} {s t u : State} {m m1 : Memory} {sp d a n ret ptr cap off i k : Nat} {ds : List Nat} {xs : Bytes}

abbrev D.read (z : D) := z.pc+0x78
abbrev D.test (z : D) := z.pc+0x5c
abbrev D.save (z : D) := z.pc+0x63
abbrev D.resume (z : D) := z.pc+0xa9
abbrev D.sums (z : D) := z.pc+0xb0
abbrev D.sumHead (z : D) := z.pc+0xd0
abbrev D.pack (z : D) := z.pc+0x129
abbrev D.init3 (z : D) := z.pc+0x161
abbrev D.last3 (z : D) := z.pc+0x19d
abbrev D.merge (z : D) := z.pc+0x1bc
abbrev D.endAt (z : D) := z.pc+0x1e9

abbrev pushes := [3,12,13,14,15,5]

def startMem (s : State) (sp d : Nat) :=
  let m := (spill s (sp+72) pushes).writeLE (sp+64) 8 d
  ((m.writeLE (sp+8) 8 0).writeLE (sp+16) 8 4).writeLE (sp+24) 8 0

def Enter (z : D) : Prop :=
  ∀ (s : State) (sp d : Nat), s.rip = BitVec.ofNat 64 z.pc →
    s.regs 4 = BitVec.ofNat 64 (sp+120) → s.regs 7 = BitVec.ofNat 64 d →
    sp+128 ≤ 2^47 → d < 2^47 → s.mem.accessible sp 128 true →
    ReachesRet image (BitVec.ofNat 64 z.read) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 0 = 4 ∧ t.regs 14 = s.regs 6 ∧
      t.regs 5 = 0 ∧ t.regs 13 = 0 ∧ t.regs 12 = 0 ∧ t.regs 15 = 0 ∧
      t.mem = startMem s sp d

macro "dig_enter " hd:num : tactic => `(tactic| (
  intro s sp d pc h4 h7 hi hd hw
  janus64_run until [$hd]
  exact ⟨by bv_omega,rfl⟩))

theorem enter16 : Enter d16 := by dig_enter 0x209848
theorem enter24 : Enter d24 := by dig_enter 0x20fbe8
theorem enter32 : Enter d32 := by dig_enter 0x2162c8

def carry (x : Nat) (b : BitVec 8) := (x*256+b.toNat)%2^32

theorem hi4 (x : Nat) (b : BitVec 8) : carry x b / 16 % 16 = b.toNat / 16 := by
  have := b.isLt;unfold carry;omega

theorem lo4 (x : Nat) (b : BitVec 8) : carry x b % 16 = b.toNat % 16 := by
  have := b.isLt;unfold carry;omega

theorem carry_lt (x : Nat) (b : BitVec 8) : carry x b < 2^32 := Nat.mod_lt _ (by decide)

def Fixed (s t : State) : Prop :=
  t.regs 4 = s.regs 4 ∧ t.regs 0 = s.regs 0 ∧ t.regs 14 = s.regs 14 ∧
  t.regs 13 = s.regs 13 ∧ t.mem = s.mem

def High (z : D) : Prop :=
  ∀ (s : State) (a j x : Nat), s.rip = BitVec.ofNat 64 z.read →
    s.regs 5 = BitVec.ofNat 64 j → s.regs 12 = BitVec.ofNat 64 x → s.regs 15 = 0 →
    j < z.n → x < 2^32 → a+z.n ≤ 2^47 → s.regs 14 = BitVec.ofNat 64 a →
    s.mem.accessible a z.n false →
    let y := carry x (s.mem.bytes (a+j))
    ReachesRet image (BitVec.ofNat 64 z.test) s fun t =>
      t.regs 5 = BitVec.ofNat 64 (j+1) ∧ t.regs 12 = BitVec.ofNat 64 y ∧
      t.regs 15 = 4 ∧ t.regs 3 = BitVec.ofNat 64 (y/16) ∧ Fixed s t

def Low (z : D) : Prop :=
  ∀ (s : State) (x : Nat), s.rip = BitVec.ofNat 64 z.read →
    s.regs 12 = BitVec.ofNat 64 x → s.regs 15 = 4 → x < 2^32 →
    ReachesRet image (BitVec.ofNat 64 z.test) s fun t =>
      t.regs 5 = s.regs 5 ∧ t.regs 12 = s.regs 12 ∧ t.regs 15 = 0 ∧
      t.regs 3 = BitVec.ofNat 64 x ∧ Fixed s t

end Digits
end HarnessX86.Process
