import HarnessX86.Arena
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Arena

theorem aligned1 (off : Nat) (h : off ≤ 16777216) :
    18446744073709551615 &&& (off+1+2264495) = off+1+2264495 ∧
    18446744073709551615#64 &&& (BitVec.ofNat 64 (off+1) + 2264495#64) = BitVec.ofNat 64 (2264496+off) ∧
    (18446744073707287120 + (off+1+2264495)) % 18446744073709551616 =
      off := by
  have ma : 18446744073709551615 &&& (off+1+2264495) = off+1+2264495 := by
    have e : (off+1+2264495) &&& (2^64-1) = (off+1+2264495) % 2^64 :=
      Nat.and_two_pow_sub_one_eq_mod _ 64
    exact (Nat.and_comm ..).trans (e.trans (Nat.mod_eq_of_lt (by omega)))
  have mb : 18446744073709551615#64 &&& (BitVec.ofNat 64 (off+1) + 2264495#64) =
      BitVec.ofNat 64 (2264496+off) := by
    have e := congrArg (BitVec.ofNat 64) ma
    rw [BitVec.ofNat_and,BitVec.ofNat_add] at e
    exact e.trans (by bv_omega)
  exact ⟨ma,mb,by omega⟩

theorem aligned4 (off : Nat) (h : off ≤ 16777216) :
    18446744073709551612 &&& (off+2264499) = 4*((2264496+off+3)/4) ∧
    18446744073709551612#64 &&& (BitVec.ofNat 64 off + 2264499#64) = BitVec.ofNat 64 (4*((2264496+off+3)/4)) ∧
    (18446744073707287120 + (4*((2264496+off+3)/4))) % 18446744073709551616 =
      4*((2264496+off+3)/4)-2264496 := by
  have ma : 18446744073709551612 &&& (off+2264499) = 4*((2264496+off+3)/4) := by
    exact (Nat.and_comm ..).trans ((Memops.mask4 (off+2264499) (by omega)).trans (by omega))
  have mb : 18446744073709551612#64 &&& (BitVec.ofNat 64 off + 2264499#64) =
      BitVec.ofNat 64 (4*((2264496+off+3)/4)) := by
    have e := congrArg (BitVec.ofNat 64) ma
    rw [BitVec.ofNat_and,BitVec.ofNat_add] at e
    exact e
  exact ⟨ma,mb,by omega⟩

end Arena
end HarnessX86.Process
