/-
`fors_pk_from_sig::<16>`'s byte gather after `thash_pair` (`0x228be0`): the 16 output bytes
reassembled into two little-endian words.
-/
import Harness.Shake.Fpk16Code
import Harness.MemOps
import Harness.Sponge.Finish
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps

namespace Harness.Shake.Fpk16

/-- A byte of an `orr`/`lsl` assembly equals its source, bit by bit. -/
macro "gather_byte" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  iterate 8 (
    rcases j with _ | j
    · simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth])
  omega))

set_option maxHeartbeats 8000000 in
theorem gather_lo (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) :
    unpack64 (BitVec.zeroExtend 64 c2 <<< 16 ||| BitVec.zeroExtend 64 c3 <<< 24 |||
        (BitVec.zeroExtend 64 c0 ||| BitVec.zeroExtend 64 c1 <<< 8) |||
      BitVec.setWidth 64
          (BitVec.setWidth 32 (BitVec.zeroExtend 64 c6 <<< 16) ||| BitVec.zeroExtend 32 c7 <<< 24 |||
            (BitVec.zeroExtend 32 c4 ||| BitVec.zeroExtend 32 c5 <<< 8)) <<< 32) = [c0, c1, c2, c3, c4, c5, c6, c7] := by
  simp only [unpack64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> gather_byte

set_option maxHeartbeats 8000000 in
theorem gather_hi (c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8) :
    unpack64 (BitVec.zeroExtend 64 c10 <<< 16 ||| BitVec.zeroExtend 64 c11 <<< 24 |||
        (BitVec.zeroExtend 64 c8 ||| BitVec.zeroExtend 64 c9 <<< 8) |||
      BitVec.setWidth 64
          (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.zeroExtend 64 c14)) <<< 16) |||
              BitVec.setWidth 32 (BitVec.zeroExtend 64 c15) <<< 24 |||
            (BitVec.setWidth 32 (BitVec.zeroExtend 64 c12) |||
              BitVec.setWidth 32 (BitVec.zeroExtend 64 c13) <<< 8)) <<< 32) = [c8, c9, c10, c11, c12, c13, c14, c15] := by
  simp only [unpack64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> gather_byte

end Harness.Shake.Fpk16
