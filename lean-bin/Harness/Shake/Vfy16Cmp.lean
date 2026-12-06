/-
`slh_verify_internal::<16>`'s final compare (`0x22da34`): the public key's root, reassembled
from the halfwords spilled before `h_msg`, against the hypertree's node at `sp + 0x70`.
-/
import Harness.Shake.Vfy16Code
import Harness.Shake.Fpk16Climb
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps

namespace Harness.Shake.Vfy16

arm64_proof_prelude

theorem pack_eq_iff (b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 = c7 ++ c6 ++ c5 ++ c4 ++ c3 ++ c2 ++ c1 ++ c0) ↔
      [b0, b1, b2, b3, b4, b5, b6, b7] = [c0, c1, c2, c3, c4, c5, c6, c7] := by
  constructor
  · intro h; rw [← unpack64_pack64, h, unpack64_pack64]
  · intro h; simp only [List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; rfl

set_option maxHeartbeats 8000000 in
/-- The root word the compare builds from four halfwords. -/
theorem rootw (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) :
    (BitVec.zeroExtend 64 (c1 ++ c0) ||| BitVec.zeroExtend 64 (c3 ++ c2) <<< 16 |||
      BitVec.setWidth 64 (BitVec.zeroExtend 32 (c5 ++ c4) ||| BitVec.zeroExtend 32 (c7 ++ c6) <<< 16) <<< 32) =
    c7 ++ c6 ++ c5 ++ c4 ++ c3 ++ c2 ++ c1 ++ c0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  iterate 64 (
    rcases j with _ | j
    · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_append]
      simp)
  omega

theorem cmp_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8) :
    (if (if (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 ==
              c7 ++ c6 ++ c5 ++ c4 ++ c3 ++ c2 ++ c1 ++ c0) = true then
            (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8 !=
              c15 ++ c14 ++ c13 ++ c12 ++ c11 ++ c10 ++ c9 ++ c8)
          else true) = true then 0#64 else 1#64) =
      (if [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =
          [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] then 1#64 else 0#64) := by
  have e : ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =
      [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) ↔
      ([b0, b1, b2, b3, b4, b5, b6, b7] = [c0, c1, c2, c3, c4, c5, c6, c7] ∧
       [b8, b9, b10, b11, b12, b13, b14, b15] = [c8, c9, c10, c11, c12, c13, c14, c15]) := by
    simp only [List.cons.injEq, and_true, and_assoc]
  have k1 := pack_eq_iff b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7
  have k2 := pack_eq_iff b8 b9 b10 b11 b12 b13 b14 b15 c8 c9 c10 c11 c12 c13 c14 c15
  by_cases e1 : [b0, b1, b2, b3, b4, b5, b6, b7] = [c0, c1, c2, c3, c4, c5, c6, c7] <;>
  by_cases e2 : [b8, b9, b10, b11, b12, b13, b14, b15] = [c8, c9, c10, c11, c12, c13, c14, c15] <;>
  simp only [e, e1, e2, ← k1, ← k2] at * <;> simp_all

end Harness.Shake.Vfy16
