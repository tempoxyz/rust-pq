import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Sibling
import Harness.Sha2.Sign32Secret
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Sha2.Sha256FromOk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32
arm64_proof_prelude

theorem seedSplit (sp : BitVec 64) (xs : List (BitVec 8)) (hx : xs.length = 32) :
    ((sp + 256#64) ↦ₛ xs) =
    ((sp + 256#64) ↦₁₆ ((xs.getD 1 0#8) ++ (xs.getD 0 0#8))) ∗
       ((sp + 258#64) ↦₁₆ ((xs.getD 3 0#8) ++ (xs.getD 2 0#8))) ∗
       ((sp + 260#64) ↦₁₆ ((xs.getD 5 0#8) ++ (xs.getD 4 0#8))) ∗
       ((sp + 262#64) ↦₁₆ ((xs.getD 7 0#8) ++ (xs.getD 6 0#8))) ∗
       ((sp + 264#64) ↦₁₆ ((xs.getD 9 0#8) ++ (xs.getD 8 0#8))) ∗
       ((sp + 266#64) ↦₁₆ ((xs.getD 11 0#8) ++ (xs.getD 10 0#8))) ∗
       ((sp + 268#64) ↦₁₆ ((xs.getD 13 0#8) ++ (xs.getD 12 0#8))) ∗
       ((sp + 270#64) ↦₁₆ ((xs.getD 15 0#8) ++ (xs.getD 14 0#8))) ∗
       ((sp + 272#64) ↦₁₆ ((xs.getD 17 0#8) ++ (xs.getD 16 0#8))) ∗
       ((sp + 274#64) ↦₁₆ ((xs.getD 19 0#8) ++ (xs.getD 18 0#8))) ∗
       ((sp + 276#64) ↦₁₆ ((xs.getD 21 0#8) ++ (xs.getD 20 0#8))) ∗
       ((sp + 278#64) ↦₁₆ ((xs.getD 23 0#8) ++ (xs.getD 22 0#8))) ∗
       ((sp + 280#64) ↦₁₆ ((xs.getD 25 0#8) ++ (xs.getD 24 0#8))) ∗
       ((sp + 282#64) ↦₁₆ ((xs.getD 27 0#8) ++ (xs.getD 26 0#8))) ∗
       ((sp + 284#64) ↦₁₆ ((xs.getD 29 0#8) ++ (xs.getD 28 0#8))) ∗
       ((sp + 286#64) ↦₁₆ ((xs.getD 31 0#8) ++ (xs.getD 30 0#8))) := by
  match xs,hx with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31],_ =>
    simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
      ← pointsToBytes2_eq_pointsTo16, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
      BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem layerSplit (p : BitVec 64) :
    (p ↦₃₂ 0#32) = (p ↦₈ 0#8) ∗ ((p+1#64) ↦₈ 0#8) ∗
      ((p+2#64) ↦₈ 0#8) ∗ ((p+3#64) ↦₈ 0#8) := by
  rw [show 0#32 = 0#8 ++ 0#8 ++ 0#8 ++ 0#8 from rfl,← pointsToBytes4_eq_pointsTo32]
  simp only [pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.add_assoc,BitVec.reduceAdd]

theorem envView (s : State) (d : Info) (dp : BitVec 64) (g : Valid d 32) (loc : Local d s.sp) :
    Env d ∗
       ((s.sp + 624#64) ↦₆₄ dp) ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64) =
    ((s.sp + 256#64) ↦₁₆ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8))) ∗
       ((s.sp + 258#64) ↦₁₆ ((d.sk.getD 3 0#8) ++ (d.sk.getD 2 0#8))) ∗
       ((s.sp + 260#64) ↦₁₆ ((d.sk.getD 5 0#8) ++ (d.sk.getD 4 0#8))) ∗
       ((s.sp + 262#64) ↦₁₆ ((d.sk.getD 7 0#8) ++ (d.sk.getD 6 0#8))) ∗
       ((s.sp + 264#64) ↦₁₆ ((d.sk.getD 9 0#8) ++ (d.sk.getD 8 0#8))) ∗
       ((s.sp + 266#64) ↦₁₆ ((d.sk.getD 11 0#8) ++ (d.sk.getD 10 0#8))) ∗
       ((s.sp + 268#64) ↦₁₆ ((d.sk.getD 13 0#8) ++ (d.sk.getD 12 0#8))) ∗
       ((s.sp + 270#64) ↦₁₆ ((d.sk.getD 15 0#8) ++ (d.sk.getD 14 0#8))) ∗
       ((s.sp + 272#64) ↦₁₆ ((d.sk.getD 17 0#8) ++ (d.sk.getD 16 0#8))) ∗
       ((s.sp + 274#64) ↦₁₆ ((d.sk.getD 19 0#8) ++ (d.sk.getD 18 0#8))) ∗
       ((s.sp + 276#64) ↦₁₆ ((d.sk.getD 21 0#8) ++ (d.sk.getD 20 0#8))) ∗
       ((s.sp + 278#64) ↦₁₆ ((d.sk.getD 23 0#8) ++ (d.sk.getD 22 0#8))) ∗
       ((s.sp + 280#64) ↦₁₆ ((d.sk.getD 25 0#8) ++ (d.sk.getD 24 0#8))) ∗
       ((s.sp + 282#64) ↦₁₆ ((d.sk.getD 27 0#8) ++ (d.sk.getD 26 0#8))) ∗
       ((s.sp + 284#64) ↦₁₆ ((d.sk.getD 29 0#8) ++ (d.sk.getD 28 0#8))) ∗
       ((s.sp + 286#64) ↦₁₆ ((d.sk.getD 31 0#8) ++ (d.sk.getD 30 0#8))) ∗
       ((s.sp + 472#64) ↦₃₂ (iv d).1) ∗
       ((s.sp + 476#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 480#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 484#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 488#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 492#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 496#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 500#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 560#64) ↦₆₄ d.tree) ∗
       ((s.sp + 568#64) ↦₈ 0#8) ∗
       ((s.sp + 576#64) ↦₃₂ d.kp) ∗
       ((s.sp + 624#64) ↦₆₄ dp) ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64) ∗
       ((s.sp + 569#64) ↦₈ 0#8) ∗
       ((s.sp + 570#64) ↦₈ 0#8) ∗
       ((s.sp + 571#64) ↦₈ 0#8) ∗
       ((s.sp + 572#64) ↦₃₂ 3#32) ∗
       Tables ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       ThashVals16.Tab2 := by
  obtain ⟨sk,seed,ap⟩ := loc
  simp only [Env,Info.A,sk,seed,ap,BitVec.add_assoc,BitVec.reduceAdd]
  rw [layerSplit, seedSplit s.sp d.sk g.sk, iv_eq d, enc32_cells8]
  simp only [BitVec.add_assoc,BitVec.reduceAdd]
  frame_perm

end Harness.Sha2.Sign32
