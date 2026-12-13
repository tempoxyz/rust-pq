import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Sibling
import Harness.Sha2.Sign16Secret
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Sha2.Sha256FromOk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16
arm64_proof_prelude

theorem seedSplit (sp : BitVec 64) (xs : List (BitVec 8)) (hx : xs.length = 16) :
    ((sp + 296#64) ↦ₛ xs) =
    ((sp + 296#64) ↦₁₆ ((xs.getD 1 0#8) ++ (xs.getD 0 0#8))) ∗
       ((sp + 298#64) ↦₁₆ ((xs.getD 3 0#8) ++ (xs.getD 2 0#8))) ∗
       ((sp + 300#64) ↦₁₆ ((xs.getD 5 0#8) ++ (xs.getD 4 0#8))) ∗
       ((sp + 302#64) ↦₁₆ ((xs.getD 7 0#8) ++ (xs.getD 6 0#8))) ∗
       ((sp + 304#64) ↦₁₆ ((xs.getD 9 0#8) ++ (xs.getD 8 0#8))) ∗
       ((sp + 306#64) ↦₁₆ ((xs.getD 11 0#8) ++ (xs.getD 10 0#8))) ∗
       ((sp + 308#64) ↦₁₆ ((xs.getD 13 0#8) ++ (xs.getD 12 0#8))) ∗
       ((sp + 310#64) ↦₁₆ ((xs.getD 15 0#8) ++ (xs.getD 14 0#8))) := by
  match xs,hx with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15],_ =>
    simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
      ← pointsToBytes2_eq_pointsTo16, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
      BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem layerSplit (p : BitVec 64) :
    (p ↦₃₂ 0#32) = (p ↦₈ 0#8) ∗ ((p+1#64) ↦₈ 0#8) ∗
      ((p+2#64) ↦₈ 0#8) ∗ ((p+3#64) ↦₈ 0#8) := by
  rw [show 0#32 = 0#8 ++ 0#8 ++ 0#8 ++ 0#8 from rfl,← pointsToBytes4_eq_pointsTo32]
  simp only [pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.add_assoc,BitVec.reduceAdd]

theorem envView (s : State) (d : Info) (dp : BitVec 64) (g : Valid d 16) (loc : Local d s.sp) :
    Env d ∗
       ((s.sp + 4856#64) ↦₆₄ dp) =
    ((s.sp + 296#64) ↦₁₆ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8))) ∗
       ((s.sp + 298#64) ↦₁₆ ((d.sk.getD 3 0#8) ++ (d.sk.getD 2 0#8))) ∗
       ((s.sp + 300#64) ↦₁₆ ((d.sk.getD 5 0#8) ++ (d.sk.getD 4 0#8))) ∗
       ((s.sp + 302#64) ↦₁₆ ((d.sk.getD 7 0#8) ++ (d.sk.getD 6 0#8))) ∗
       ((s.sp + 304#64) ↦₁₆ ((d.sk.getD 9 0#8) ++ (d.sk.getD 8 0#8))) ∗
       ((s.sp + 306#64) ↦₁₆ ((d.sk.getD 11 0#8) ++ (d.sk.getD 10 0#8))) ∗
       ((s.sp + 308#64) ↦₁₆ ((d.sk.getD 13 0#8) ++ (d.sk.getD 12 0#8))) ∗
       ((s.sp + 310#64) ↦₁₆ ((d.sk.getD 15 0#8) ++ (d.sk.getD 14 0#8))) ∗
       ((s.sp + 448#64) ↦₃₂ (iv d).1) ∗
       ((s.sp + 452#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 456#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 460#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 464#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 468#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 472#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 476#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 560#64) ↦₆₄ d.tree) ∗
       ((s.sp + 568#64) ↦₈ 0#8) ∗
       ((s.sp + 576#64) ↦₃₂ d.kp) ∗
       ((s.sp + 4856#64) ↦₆₄ dp) ∗
       ((s.sp + 569#64) ↦₈ 0#8) ∗
       ((s.sp + 570#64) ↦₈ 0#8) ∗
       ((s.sp + 571#64) ↦₈ 0#8) ∗
       ((s.sp + 572#64) ↦₃₂ 3#32) ∗
       Tables ∗
       KTab ∗
       Kg16.PairLen := by
  obtain ⟨sk,seed,ap⟩ := loc
  simp only [Env,Info.A,sk,seed,ap,BitVec.add_assoc,BitVec.reduceAdd]
  rw [layerSplit, seedSplit s.sp d.sk g.sk, iv_eq d, enc32_cells8]
  simp only [BitVec.add_assoc,BitVec.reduceAdd]
  frame_perm

end Harness.Sha2.Sign16
