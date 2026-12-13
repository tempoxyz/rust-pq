import Harness.Sha2.ThashVals16Vec2
open Arm64 ProofLib Harness.Adrs
namespace Harness.Sha2.Signing
arm64_proof_prelude

theorem upper (x : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 x >>> 16) =
      0#8 ++ 0#8 ++ x.extractLsb' 24 8 ++ x.extractLsb' 16 8 := by bv_slice

theorem undo (x : BitVec 32) :
    BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64 (be32 x))) = x := by
  rw [ThashVals16.Vec.rvbe];unfold be32;bv_slice

theorem low (a b : BitVec 32) : BitVec.truncate 32 (a ++ b) = b := by bv_slice
theorem high (a b : BitVec 32) : BitVec.truncate 32 ((a ++ b) >>> 32) = a := by bv_slice

theorem insertIndex (t : BitVec 32) (a b : BitVec 8) :
    BitVec.setWidth 64
      (BitVec.setWidth 32
        ((BitVec.setWidth 32 (BitVec.zeroExtend 64 (0#16 ++ (b ++ a))) ++
            BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64 t))) >>> 16)) =
    BitVec.setWidth 64 (be32 (t.extractLsb' 8 8 ++ t.extractLsb' 0 8 ++ a ++ b)) := by
  rw [ThashVals16.Vec.rvbe];unfold be32;bv_slice

theorem extend {i : Nat} (h : i < 2^32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 i) = BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega

end Harness.Sha2.Signing
