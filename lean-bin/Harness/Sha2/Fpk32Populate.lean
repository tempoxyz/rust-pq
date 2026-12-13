import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Store
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk32Wide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.Forest Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

theorem wideCells (b w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 64) :
    ((b + 4528#64) ↦ₛ enc64 [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]) =
    (((b + 4528#64) ↦₆₄ w0) ∗ ((b + 4536#64) ↦₆₄ w1) ∗ ((b + 4544#64) ↦₆₄ w2) ∗ ((b + 4552#64) ↦₆₄ w3) ∗ ((b + 4560#64) ↦₆₄ w4) ∗ ((b + 4568#64) ↦₆₄ w5) ∗ ((b + 4576#64) ↦₆₄ w6) ∗ ((b + 4584#64) ↦₆₄ w7) ∗ ((b + 4592#64) ↦₆₄ w8) ∗ ((b + 4600#64) ↦₆₄ w9) ∗ ((b + 4608#64) ↦₆₄ w10) ∗ ((b + 4616#64) ↦₆₄ w11) ∗ ((b + 4624#64) ↦₆₄ w12) ∗ ((b + 4632#64) ↦₆₄ w13) ∗ ((b + 4640#64) ↦₆₄ w14) ∗ ((b + 4648#64) ↦₆₄ w15)) := by
  have h := cells_enc64 (b + 4528#64) [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] 0
  simp only [Nat.mul_zero, BitVec.add_zero] at h
  rw [← h]
  simp only [C512.cells, List.map_cons, List.map_nil, Nat.reduceMul, Nat.reduceAdd, Nat.zero_add,
    Nat.mul_zero, BitVec.add_zero, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

theorem wideOpen (b : BitVec 64) :
    memRegion (b + 4528#64) 128 = ∃∗ w0, ∃∗ w1, ∃∗ w2, ∃∗ w3, ∃∗ w4, ∃∗ w5, ∃∗ w6, ∃∗ w7, ∃∗ w8, ∃∗ w9, ∃∗ w10, ∃∗ w11, ∃∗ w12, ∃∗ w13, ∃∗ w14, ∃∗ w15,
      (((b + 4528#64) ↦₆₄ w0) ∗ ((b + 4536#64) ↦₆₄ w1) ∗ ((b + 4544#64) ↦₆₄ w2) ∗ ((b + 4552#64) ↦₆₄ w3) ∗ ((b + 4560#64) ↦₆₄ w4) ∗ ((b + 4568#64) ↦₆₄ w5) ∗ ((b + 4576#64) ↦₆₄ w6) ∗ ((b + 4584#64) ↦₆₄ w7) ∗ ((b + 4592#64) ↦₆₄ w8) ∗ ((b + 4600#64) ↦₆₄ w9) ∗ ((b + 4608#64) ↦₆₄ w10) ∗ ((b + 4616#64) ↦₆₄ w11) ∗ ((b + 4624#64) ↦₆₄ w12) ∗ ((b + 4632#64) ↦₆₄ w13) ∗ ((b + 4640#64) ↦₆₄ w14) ∗ ((b + 4648#64) ↦₆₄ w15)) := by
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

set_option maxHeartbeats 16000000 in
theorem populate (s : State) (d : Args) (out : BitVec 64) (j ti : Nat) (l r : Parts)
    (ht : ti < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2253d0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (rs : Mix s out ti l r)
    (next : ∀ t : State, t.pc = 0x225470#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Work t out → t.readReg64 (.gpr 8#5) = 0#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 64#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 168#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 176#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 208#64) ↦₆₄ r.m1) ∗
       ((s.sp + 216#64) ↦₆₄ r.m2) ∗
       ((s.sp + 224#64) ↦₆₄ r.hi.setWidth 64) ∗
       ((s.sp + 4528#64) ↦ₛ enc64 (Spec.SHA512.blockWords (payloadBlock d j ti l r))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 64#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 168#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 176#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 208#64) ↦₆₄ r.m1) ∗
       ((s.sp + 216#64) ↦₆₄ r.m2) ∗
       ((s.sp + 224#64) ↦₆₄ r.hi.setWidth 64) ∗
       memRegion (s.sp + 4528#64) 128 ∗ F) post := by
  rw [wideOpen]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun w0 => ?_
  refine SepWP.exists_elim fun w1 => ?_
  refine SepWP.exists_elim fun w2 => ?_
  refine SepWP.exists_elim fun w3 => ?_
  refine SepWP.exists_elim fun w4 => ?_
  refine SepWP.exists_elim fun w5 => ?_
  refine SepWP.exists_elim fun w6 => ?_
  refine SepWP.exists_elim fun w7 => ?_
  refine SepWP.exists_elim fun w8 => ?_
  refine SepWP.exists_elim fun w9 => ?_
  refine SepWP.exists_elim fun w10 => ?_
  refine SepWP.exists_elim fun w11 => ?_
  refine SepWP.exists_elim fun w12 => ?_
  refine SepWP.exists_elim fun w13 => ?_
  refine SepWP.exists_elim fun w14 => ?_
  refine SepWP.exists_elim fun w15 => ?_
  simp only [sepConj_assoc]
  refine putWords s d out j ti l r w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 ht F target post hpc hrun hal rs ?_
  intro t tp tr ta ts rt t8 ct z2 hz
  subst z2
  refine C512.pre_eq ?_ (next t tp tr ta ts rt t8 ct)
  rw [words_eq,baseWords,wideCells]
  simp only [sepConj_assoc]

end Harness.Sha2.Fpk32
