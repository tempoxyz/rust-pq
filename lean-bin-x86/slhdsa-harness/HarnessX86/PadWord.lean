import HarnessX86.Pad
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


/-- Some monomorphizations toggle the final SHAKE padding bit with a
single word XOR instead of an XOR on the highest-addressed byte. -/
theorem xorHighByte (m : Memory) (a : Nat) :
    m.writeLE a 8 (m.readLE a 8 ^^^ 9223372036854775808) =
      m.writeLE (a+7) 1 ((m.bytes (a+7)) ^^^ 128#8).toNat := by
  refine mem_ext rfl (fun x => ?_)
  by_cases h : a ≤ x ∧ x < a+8
  · let i := x-a
    have hi : i < 8 := by unfold i;omega
    have e : x = a+i := by unfold i;omega
    rw [e,bytes_writeLE_inside _ (by omega) (by omega),Nat.add_sub_cancel_left]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,show 256^i = 2^(8*i) by rw [Nat.pow_mul],← Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow,Nat.shiftRight_eq_div_pow,
      show m.readLE a 8 / 2^(8*i) % 2^8 = m.readLE (a+i) 1 from
        Janus.Tactic.elem_readLE_8 m (a:=a) (by omega : i+1 ≤ 8),readLE_one]
    by_cases hi7 : i=7
    · rw [hi7,bytes_writeLE_inside _ (by omega) (by omega),Nat.sub_self,Nat.pow_zero,Nat.div_one,
        BitVec.toNat_ofNat,Nat.mod_eq_of_lt (BitVec.isLt _),BitVec.toNat_xor];rfl
    · have z : ∀ j, j < 7 → (9223372036854775808 >>> (8*j)) % 2^8 = 0 := by decide +kernel
      rw [z _ (by omega),Nat.xor_zero,bytes_writeLE_outside _ (by omega)]
  · rw [bytes_writeLE_outside _ (by omega),bytes_writeLE_outside _ (by omega)]
end HarnessX86.Process
