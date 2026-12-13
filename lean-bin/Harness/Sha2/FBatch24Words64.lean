import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch24Payload
import Harness.Sha2.Fpk24View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg24 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk24 (Parts parts_of thirdWord middleWord lastWord hiHeight)

theorem wideCells (b w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 64) :
    ((b + 13152#64) ↦ₛ enc64 [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]) =
    (((b + 13152#64) ↦₆₄ w0) ∗ ((b + 13160#64) ↦₆₄ w1) ∗ ((b + 13168#64) ↦₆₄ w2) ∗ ((b + 13176#64) ↦₆₄ w3) ∗ ((b + 13184#64) ↦₆₄ w4) ∗ ((b + 13192#64) ↦₆₄ w5) ∗ ((b + 13200#64) ↦₆₄ w6) ∗ ((b + 13208#64) ↦₆₄ w7) ∗ ((b + 13216#64) ↦₆₄ w8) ∗ ((b + 13224#64) ↦₆₄ w9) ∗ ((b + 13232#64) ↦₆₄ w10) ∗ ((b + 13240#64) ↦₆₄ w11) ∗ ((b + 13248#64) ↦₆₄ w12) ∗ ((b + 13256#64) ↦₆₄ w13) ∗ ((b + 13264#64) ↦₆₄ w14) ∗ ((b + 13272#64) ↦₆₄ w15)) := by
  have h := cells_enc64 (b + 13152#64) [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] 0
  simp only [Nat.mul_zero, BitVec.add_zero] at h
  rw [← h]
  simp only [C512.cells, List.map_cons, List.map_nil, Nat.reduceMul, Nat.reduceAdd, Nat.zero_add,
    Nat.mul_zero, BitVec.add_zero, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

theorem wideOpen (b : BitVec 64) :
    memRegion (b + 13152#64) 128 = ∃∗ w0, ∃∗ w1, ∃∗ w2, ∃∗ w3, ∃∗ w4, ∃∗ w5, ∃∗ w6, ∃∗ w7, ∃∗ w8, ∃∗ w9, ∃∗ w10, ∃∗ w11, ∃∗ w12, ∃∗ w13, ∃∗ w14, ∃∗ w15,
      (((b + 13152#64) ↦₆₄ w0) ∗ ((b + 13160#64) ↦₆₄ w1) ∗ ((b + 13168#64) ↦₆₄ w2) ∗ ((b + 13176#64) ↦₆₄ w3) ∗ ((b + 13184#64) ↦₆₄ w4) ∗ ((b + 13192#64) ↦₆₄ w5) ∗ ((b + 13200#64) ↦₆₄ w6) ∗ ((b + 13208#64) ↦₆₄ w7) ∗ ((b + 13216#64) ↦₆₄ w8) ∗ ((b + 13224#64) ↦₆₄ w9) ∗ ((b + 13232#64) ↦₆₄ w10) ∗ ((b + 13240#64) ↦₆₄ w11) ∗ ((b + 13248#64) ↦₆₄ w12) ∗ ((b + 13256#64) ↦₆₄ w13) ∗ ((b + 13264#64) ↦₆₄ w14) ∗ ((b + 13272#64) ↦₆₄ w15)) := by
  rw [memRegion_uncons _ (n := 128) (by decide) (by decide), show (128 : Nat) - 8 = 120 from rfl,
    memRegion_uncons _ (n := 120) (by decide) (by decide), show (120 : Nat) - 8 = 112 from rfl,
    memRegion_uncons _ (n := 112) (by decide) (by decide), show (112 : Nat) - 8 = 104 from rfl,
    memRegion_uncons _ (n := 104) (by decide) (by decide), show (104 : Nat) - 8 = 96 from rfl,
    memRegion_uncons _ (n := 96) (by decide) (by decide), show (96 : Nat) - 8 = 88 from rfl,
    memRegion_uncons _ (n := 88) (by decide) (by decide), show (88 : Nat) - 8 = 80 from rfl,
    memRegion_uncons _ (n := 80) (by decide) (by decide), show (80 : Nat) - 8 = 72 from rfl,
    memRegion_uncons _ (n := 72) (by decide) (by decide), show (72 : Nat) - 8 = 64 from rfl,
    memRegion_uncons _ (n := 64) (by decide) (by decide), show (64 : Nat) - 8 = 56 from rfl,
    memRegion_uncons _ (n := 56) (by decide) (by decide), show (56 : Nat) - 8 = 48 from rfl,
    memRegion_uncons _ (n := 48) (by decide) (by decide), show (48 : Nat) - 8 = 40 from rfl,
    memRegion_uncons _ (n := 40) (by decide) (by decide), show (40 : Nat) - 8 = 32 from rfl,
    memRegion_uncons _ (n := 32) (by decide) (by decide), show (32 : Nat) - 8 = 24 from rfl,
    memRegion_uncons _ (n := 24) (by decide) (by decide), show (24 : Nat) - 8 = 16 from rfl,
    memRegion_uncons _ (n := 16) (by decide) (by decide), show (16 : Nat) - 8 = 8 from rfl,
    memRegion_uncons _ (n := 8) (by decide) (by decide), show (8 : Nat) - 8 = 0 from rfl,
    memRegion_zero]
  simp only [sepExists_sepConj_right, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

theorem encoded (s : State) (d : Info) (h ti : Nat) (l r : Parts) :
    ((s.sp + 13152#64) ↦ₛ enc64 (Spec.SHA512.blockWords (payloadBlock d h ti l r))) =
      ((s.sp + 13152#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 13160#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 13168#64) ↦₆₄ thirdWord (BitVec.ofNat 32 (h+1)) (BitVec.ofNat 32 ti) l) ∗
       ((s.sp + 13176#64) ↦₆₄ rev64 l.m0) ∗
       ((s.sp + 13184#64) ↦₆₄ rev64 l.m1) ∗
       ((s.sp + 13192#64) ↦₆₄ rev64 (middleWord l r)) ∗
       ((s.sp + 13200#64) ↦₆₄ rev64 r.m0) ∗
       ((s.sp + 13208#64) ↦₆₄ rev64 r.m1) ∗
       ((s.sp + 13216#64) ↦₆₄ lastWord r) ∗
       ((s.sp + 13224#64) ↦₆₄ 0#64) ∗
       ((s.sp + 13232#64) ↦₆₄ 0#64) ∗
       ((s.sp + 13240#64) ↦₆₄ 0#64) ∗
       ((s.sp + 13248#64) ↦₆₄ 0#64) ∗
       ((s.sp + 13256#64) ↦₆₄ 0#64) ∗
       ((s.sp + 13264#64) ↦₆₄ 0#64) ∗
       ((s.sp + 13272#64) ↦₆₄ 1584#64) := by
  rw [words_eq,baseWords,wideCells]

end Reduce

end Harness.Sha2.FBatch24
