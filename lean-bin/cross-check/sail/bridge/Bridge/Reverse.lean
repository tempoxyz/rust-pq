import Bridge.Arith

namespace Bridge
/-- The four byte insertions performed by Sail's REV loop overwrite the entire
temporary, regardless of the value chosen for its undefined initial contents. -/
theorem rev_word (initial x : BitVec 32) :
    Sail.BitVec.updateSubrange
      (Sail.BitVec.updateSubrange
        (Sail.BitVec.updateSubrange
          (Sail.BitVec.updateSubrange initial 31 24 (BitVec.extractLsb 7 0 x))
          23 16 (BitVec.extractLsb 15 8 x))
        15 8 (BitVec.extractLsb 23 16 x))
      7 0 (BitVec.extractLsb 31 24 x) =
    x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.extractLsb,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
  iterate 32 (rcases i with _ | i; · simp)
  omega

end Bridge
