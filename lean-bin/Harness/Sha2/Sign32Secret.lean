import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Sha256FromFin
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32
arm64_proof_prelude

def iv (d : Info) : Spec.SHA256.State :=
    ((seedSt d.pk)[0]!, (seedSt d.pk)[1]!, (seedSt d.pk)[2]!, (seedSt d.pk)[3]!, (seedSt d.pk)[4]!, (seedSt d.pk)[5]!, (seedSt d.pk)[6]!, (seedSt d.pk)[7]!)

theorem iv_eq (d : Info) :
    seedSt d.pk = [(iv d).1, (iv d).2.1, (iv d).2.2.1, (iv d).2.2.2.1, (iv d).2.2.2.2.1, (iv d).2.2.2.2.2.1, (iv d).2.2.2.2.2.2.1, (iv d).2.2.2.2.2.2.2] := by
  have h := seedSt_length d.pk
  unfold iv
  generalize seedSt d.pk = l at *
  match l,h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => rfl

/- The block that follows the cached public-seed block. It includes
the FORS_PRF domain, absolute leaf number and the encoded bit length. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem initWords (s : State) (d : Info) (ti : Nat) (g : Valid d 32) :
    cellsO (s.sp + 616#64) 0 (arr (Spec.SHA256.blockWords (FBatch32.raw d ti)) 0) =
    ((s.sp + 616#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 620#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 624#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 628#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 632#64) ↦₃₂ (0#8 ++ 0#8 ++ (BitVec.ofNat 32 ti).extractLsb' 24 8 ++ (BitVec.ofNat 32 ti).extractLsb' 16 8)) ∗
       ((s.sp + 636#64) ↦₃₂ ((BitVec.ofNat 32 ti).extractLsb' 8 8 ++ (BitVec.ofNat 32 ti).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8))) ∗
       ((s.sp + 640#64) ↦₃₂ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8))) ∗
       ((s.sp + 644#64) ↦₃₂ ((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8))) ∗
       ((s.sp + 648#64) ↦₃₂ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))) ∗
       ((s.sp + 652#64) ↦₃₂ ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8))) ∗
       ((s.sp + 656#64) ↦₃₂ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) ∗
       ((s.sp + 660#64) ↦₃₂ ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ (d.sk.getD 24 0#8) ++ (d.sk.getD 25 0#8))) ∗
       ((s.sp + 664#64) ↦₃₂ ((d.sk.getD 26 0#8) ++ (d.sk.getD 27 0#8) ++ (d.sk.getD 28 0#8) ++ (d.sk.getD 29 0#8))) ∗
       ((s.sp + 668#64) ↦₃₂ ((d.sk.getD 30 0#8) ++ (d.sk.getD 31 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 672#64) ↦₃₂ 0x0#32) ∗
       ((s.sp + 676#64) ↦₃₂ 0x3b0#32) ∗
       ((s.sp + 680#64) ↦ₛ List.replicate 192 0#8) := by
  rw [arr0_eq _ _ (blockWords_length _),FBatch32.raw,Info.addr]
  have e : (toSpec 0#32 d.tree 6#32 d.kp (BitVec.ofNat 32 0) (BitVec.ofNat 32 ti)).compress = _ :=
    ThashVals16.adc_eq 0#32 d.tree 6#32 d.kp (BitVec.ofNat 32 0) (BitVec.ofNat 32 ti)
  rw [e]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31,hs⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31, d.sk = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] := by
    have k := g.sk
    generalize d.sk = L at *
    match L,k with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31],_ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31,rfl⟩
  rw [hs]
  change ((s.sp + 616#64) ↦ₛ enc32 (Spec.SHA256.blockWords
    [0#8, (d.tree).extractLsb' 56 8, (d.tree).extractLsb' 48 8, (d.tree).extractLsb' 40 8, (d.tree).extractLsb' 32 8, (d.tree).extractLsb' 24 8, (d.tree).extractLsb' 16 8, (d.tree).extractLsb' 8 8,
      (d.tree).extractLsb' 0 8, 6#8, (d.kp).extractLsb' 24 8, (d.kp).extractLsb' 16 8, (d.kp).extractLsb' 8 8, (d.kp).extractLsb' 0 8, 0#8, 0#8,
      0#8, 0#8, (BitVec.ofNat 32 ti).extractLsb' 24 8, (BitVec.ofNat 32 ti).extractLsb' 16 8, (BitVec.ofNat 32 ti).extractLsb' 8 8, (BitVec.ofNat 32 ti).extractLsb' 0 8, b0, b1,
      b2, b3, b4, b5, b6, b7, b8, b9,
      b10, b11, b12, b13, b14, b15, b16, b17,
      b18, b19, b20, b21, b22, b23, b24, b25,
      b26, b27, b28, b29, b30, b31, 128#8, 0#8,
      0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 3#8, 176#8])) ∗ _ = _
  rw [blockWords64,words16]
  simp only [BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]
  rfl

theorem sk_value (d : Info) (ti : Nat) (r : Spec.SHA256.State)
    (hr : r = rounds (Spec.SHA256.schedule (FBatch32.raw d ti)) (iv d) 64) :
    FBatch32.secret d ti =
    [((r.1 + (iv d).1)).extractLsb' 24 8, ((r.1 + (iv d).1)).extractLsb' 16 8, ((r.1 + (iv d).1)).extractLsb' 8 8, ((r.1 + (iv d).1)).extractLsb' 0 8,
      ((r.2.1 + (iv d).2.1)).extractLsb' 24 8, ((r.2.1 + (iv d).2.1)).extractLsb' 16 8, ((r.2.1 + (iv d).2.1)).extractLsb' 8 8, ((r.2.1 + (iv d).2.1)).extractLsb' 0 8,
      ((r.2.2.1 + (iv d).2.2.1)).extractLsb' 24 8, ((r.2.2.1 + (iv d).2.2.1)).extractLsb' 16 8, ((r.2.2.1 + (iv d).2.2.1)).extractLsb' 8 8, ((r.2.2.1 + (iv d).2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.1 + (iv d).2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.1 + (iv d).2.2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.2.1 + (iv d).2.2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.2.1 + (iv d).2.2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.2.1 + (iv d).2.2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.2.1 + (iv d).2.2.2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.2.2.1 + (iv d).2.2.2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.2.2.1 + (iv d).2.2.2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.2.2.1 + (iv d).2.2.2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.2.2.1 + (iv d).2.2.2.2.2.2.1)).extractLsb' 24 8, ((r.2.2.2.2.2.2.1 + (iv d).2.2.2.2.2.2.1)).extractLsb' 16 8, ((r.2.2.2.2.2.2.1 + (iv d).2.2.2.2.2.2.1)).extractLsb' 8 8, ((r.2.2.2.2.2.2.1 + (iv d).2.2.2.2.2.2.1)).extractLsb' 0 8,
      ((r.2.2.2.2.2.2.2 + (iv d).2.2.2.2.2.2.2)).extractLsb' 24 8, ((r.2.2.2.2.2.2.2 + (iv d).2.2.2.2.2.2.2)).extractLsb' 16 8, ((r.2.2.2.2.2.2.2 + (iv d).2.2.2.2.2.2.2)).extractLsb' 8 8, ((r.2.2.2.2.2.2.2 + (iv d).2.2.2.2.2.2.2)).extractLsb' 0 8] := by
  unfold FBatch32.secret
  rw [iv_eq]
  erw [SF256.compress_eq (iv d).1 (iv d).2.1 (iv d).2.2.1 (iv d).2.2.2.1 (iv d).2.2.2.2.1 (iv d).2.2.2.2.2.1 (iv d).2.2.2.2.2.2.1 (iv d).2.2.2.2.2.2.2 _ r hr.symm,trunc32,SF256.digest8]
  rfl

end Harness.Sha2.Sign32
