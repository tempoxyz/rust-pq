import Harness.Sha2.FTree
import Harness.Shake.Xmss16Spec

namespace Harness.Sha2.FTree

theorem previousHeight {z : Nat} (hz : z + 1 < 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (z+1) - 1#32) = BitVec.ofNat 64 z := by
  rw [BitVec.ofNat_add,show BitVec.ofNat 32 1 = 1#32 from rfl,BitVec.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega

theorem leftIndex {i : Nat} (hi : 2*i + 1 + 1 < 2^32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 i <<< 1) = BitVec.ofNat 64 (2*i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

theorem rightIndex {i : Nat} (hi : 2*i + 1 + 1 < 2^32) :
    1#64 ||| BitVec.setWidth 64 ((BitVec.ofNat 32 i &&& 2147483647#32) <<< 1) =
      BitVec.ofNat 64 (2*i+1) := by
  have e : BitVec.ofNat 32 i &&& 2147483647#32 = BitVec.ofNat 32 i := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,show (2147483647#32).toNat = 2^31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ofNat];omega
  rw [e,leftIndex hi,BitVec.or_comm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 2*i < 2^64),
    show (1#64).toNat = 1 from rfl,Shake.Xmss16.two_mul_or_one,BitVec.toNat_ofNat]
  omega

end Harness.Sha2.FTree
