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

theorem carry_ok (m : Memory) (a x : Nat) :
    BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 (m.readLE a 1)))) |||
       BitVec.setWidth 32
         (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x))) <<< 8)))
        = BitVec.ofNat 64 (carry x (m.bytes a)) := by
  apply BitVec.eq_of_toNat_eq
  have hb := (m.bytes a).isLt
  simp only [readLE_one,BitVec.toNat_setWidth,BitVec.toNat_or,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft]
  rw [show (((m.bytes a).toNat % 2^8 % 2^32) % 2^64) % 2^32 = (m.bytes a).toNat by omega]
  simp only [Nat.shiftLeft_eq,Nat.reducePow]
  rw [show ((x % 18446744073709551616 % 4294967296 % 18446744073709551616 % 4294967296 * 256 %
    4294967296) % 18446744073709551616) % 4294967296 = (x%16777216) <<< 8 by rw [Nat.shiftLeft_eq];omega]
  rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt (by omega : (m.bytes a).toNat < 2^8),Nat.shiftLeft_eq]
  unfold carry;omega

theorem nibble (x : Nat) (h : x < 2^32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.ofNat 64 x))) >>> 4) = BitVec.ofNat 64 (x/16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  omega

macro "dig_high " test:num " or " panic:num : tactic => `(tactic| (
  intro s a j x pc r5 r12 r15 hi hx ha r14 hw y
  janus64_run until [$test,$panic]
  · refine ⟨carry_ok ..,?_,by simp [Fixed,setRegF]⟩
    rw [carry_ok]
    exact nibble _ (carry_lt ..)
  · contradiction))

macro "dig_low " test:num : tactic => `(tactic| (
  intro s x pc r12 r15 hx
  janus64_run until [$test]
  exact ⟨by bv_omega,by simp [Fixed,setRegF]⟩))

theorem high16 : High d16 := by dig_high 0x20982c or 0x2099e6
theorem low16 : Low d16 := by dig_low 0x20982c

theorem high24 : High d24 := by dig_high 0x20fbcc or 0x20fd86
theorem low24 : Low d24 := by dig_low 0x20fbcc

theorem high32 : High d32 := by dig_high 0x2162ac or 0x216466
theorem low32 : Low d32 := by dig_low 0x2162ac

end Digits
end HarnessX86.Process
