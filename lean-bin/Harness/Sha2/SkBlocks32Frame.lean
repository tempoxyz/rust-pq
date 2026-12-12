/-
sk_blocks::<32>: the frame split, the type-byte cells and the block rewrites used by skb_ok.
-/
import Harness.Sha2.SkBlocks32TailB
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SkBlocks32
open Harness.Sha2.Kg32 Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

/-- The 5312-byte frame: chain's 800 bytes below, then sk_blocks' own slots. -/
theorem frame_eq (sp : BitVec 64) :
    stackFrameAt sp skbFrame =
      stackFrameAt (sp - 4512#64) 800 ∗ memRegion (sp - 4512#64) 8 ∗
       memRegion (sp - 4512#64 + 8#64) 8 ∗
       memRegion (sp - 4512#64 + 16#64) 8 ∗
       memRegion (sp - 4512#64 + 24#64) 8 ∗
       memRegion (sp - 4512#64 + 32#64) 8 ∗
       memRegion (sp - 4512#64 + 40#64) 8 ∗
       memRegion (sp - 4512#64 + 48#64) 8 ∗
       memRegion (sp - 4512#64 + 56#64) 8 ∗
       memRegion (sp - 4512#64 + 64#64) 8 ∗
       memRegion (sp - 4512#64 + 72#64) 8 ∗
       memRegion (sp - 4512#64 + 80#64) 8 ∗
       memRegion (sp - 4512#64 + 88#64) 8 ∗
       memRegion (sp - 4512#64 + 96#64) 8 ∗
       memRegion (sp - 4512#64 + 104#64) 8 ∗
       memRegion (sp - 4512#64 + 112#64) 4 ∗
       memRegion (sp - 4512#64 + 116#64) 4 ∗
       memRegion (sp - 4512#64 + 120#64) 8 ∗
       memRegion (sp - 4512#64 + 128#64) 4288 ∗
       memRegion (sp - 96#64) 8 ∗
       memRegion (sp - 88#64) 8 ∗
       memRegion (sp - 80#64) 8 ∗
       memRegion (sp - 72#64) 8 ∗
       memRegion (sp - 64#64) 8 ∗
       memRegion (sp - 56#64) 8 ∗
       memRegion (sp - 48#64) 8 ∗
       memRegion (sp - 40#64) 8 ∗
       memRegion (sp - 32#64) 8 ∗
       memRegion (sp - 24#64) 8 ∗
       memRegion (sp - 16#64) 8 ∗
       memRegion (sp - 8#64) 8 := by
  rw [memRegion_merge (sp - 16#64) (sp - 8#64) 8 8 16 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 24#64) (sp - 16#64) 8 16 24 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 32#64) (sp - 24#64) 8 24 32 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 40#64) (sp - 32#64) 8 32 40 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 48#64) (sp - 40#64) 8 40 48 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 56#64) (sp - 48#64) 8 48 56 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 64#64) (sp - 56#64) 8 56 64 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 72#64) (sp - 64#64) 8 64 72 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 80#64) (sp - 72#64) 8 72 80 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 88#64) (sp - 80#64) 8 80 88 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 96#64) (sp - 88#64) 8 88 96 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 128#64) (sp - 96#64) 4288 96 4384 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 120#64) (sp - 4512#64 + 128#64) 8 4384 4392 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 116#64) (sp - 4512#64 + 120#64) 4 4392 4396 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 112#64) (sp - 4512#64 + 116#64) 4 4396 4400 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 104#64) (sp - 4512#64 + 112#64) 8 4400 4408 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 96#64) (sp - 4512#64 + 104#64) 8 4408 4416 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 88#64) (sp - 4512#64 + 96#64) 8 4416 4424 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 80#64) (sp - 4512#64 + 88#64) 8 4424 4432 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 72#64) (sp - 4512#64 + 80#64) 8 4432 4440 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 64#64) (sp - 4512#64 + 72#64) 8 4440 4448 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 56#64) (sp - 4512#64 + 64#64) 8 4448 4456 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 48#64) (sp - 4512#64 + 56#64) 8 4456 4464 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 40#64) (sp - 4512#64 + 48#64) 8 4464 4472 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 32#64) (sp - 4512#64 + 40#64) 8 4472 4480 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 24#64) (sp - 4512#64 + 32#64) 8 4480 4488 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 16#64) (sp - 4512#64 + 24#64) 8 4488 4496 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 8#64) (sp - 4512#64 + 16#64) 8 4496 4504 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64) (sp - 4512#64 + 8#64) 8 4504 4512 (by bv_omega) rfl (by decide)]
  rw [show skbFrame = 4512 + 800 from rfl, stackFrameAt_split sp 4512 800,
    stackFrameAt_eq_memRegion sp 4512,sepConj_comm]

theorem buf_eq (sp : BitVec 64) :
    memRegion (sp - 4512#64 + 128#64) 4288 =
      memRegion (sp - 4512#64 + 128#64) 8 ∗
       memRegion (sp - 4512#64 + 136#64) 8 ∗
       memRegion (sp - 4512#64 + 144#64) 8 ∗
       memRegion (sp - 4512#64 + 152#64) 8 ∗
       memRegion (sp - 4512#64 + 160#64) 8 ∗
       memRegion (sp - 4512#64 + 168#64) 8 ∗
       memRegion (sp - 4512#64 + 176#64) 8 ∗
       memRegion (sp - 4512#64 + 184#64) 8 ∗
       memRegion (sp - 4512#64 + 192#64) 128 ∗
       memRegion (sp - 4512#64 + 320#64) 8 ∗
       memRegion (sp - 4512#64 + 328#64) 4088 := by
  rw [memRegion_merge (sp - 4512#64 + 320#64) (sp - 4512#64 + 328#64) 8 4088 4096 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 192#64) (sp - 4512#64 + 320#64) 128 4096 4224 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 184#64) (sp - 4512#64 + 192#64) 8 4224 4232 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 176#64) (sp - 4512#64 + 184#64) 8 4232 4240 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 168#64) (sp - 4512#64 + 176#64) 8 4240 4248 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 160#64) (sp - 4512#64 + 168#64) 8 4248 4256 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 152#64) (sp - 4512#64 + 160#64) 8 4256 4264 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 144#64) (sp - 4512#64 + 152#64) 8 4264 4272 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 136#64) (sp - 4512#64 + 144#64) 8 4272 4280 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 4512#64 + 128#64) (sp - 4512#64 + 136#64) 8 4280 4288 (by bv_omega) rfl (by decide)]

theorem frame_close (sp : BitVec 64) (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u16 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 : BitVec 64)
    (u14 u15 : BitVec 32) (bs : List (BitVec 8)) (hbs : bs.length = 4288) :
    stackFrameAt (sp - 4512#64) 800 ∗
       ((sp - 4512#64) ↦₆₄ u0) ∗
       ((sp - 4512#64 + 8#64) ↦₆₄ u1) ∗
       ((sp - 4512#64 + 16#64) ↦₆₄ u2) ∗
       ((sp - 4512#64 + 24#64) ↦₆₄ u3) ∗
       ((sp - 4512#64 + 32#64) ↦₆₄ u4) ∗
       ((sp - 4512#64 + 40#64) ↦₆₄ u5) ∗
       ((sp - 4512#64 + 48#64) ↦₆₄ u6) ∗
       ((sp - 4512#64 + 56#64) ↦₆₄ u7) ∗
       ((sp - 4512#64 + 64#64) ↦₆₄ u8) ∗
       ((sp - 4512#64 + 72#64) ↦₆₄ u9) ∗
       ((sp - 4512#64 + 80#64) ↦₆₄ u10) ∗
       ((sp - 4512#64 + 88#64) ↦₆₄ u11) ∗
       ((sp - 4512#64 + 96#64) ↦₆₄ u12) ∗
       ((sp - 4512#64 + 104#64) ↦₆₄ u13) ∗
       ((sp - 4512#64 + 112#64) ↦₃₂ u14) ∗
       ((sp - 4512#64 + 116#64) ↦₃₂ u15) ∗
       ((sp - 4512#64 + 120#64) ↦₆₄ u16) ∗
       ((sp - 4512#64 + 128#64) ↦ₛ bs) ∗
       ((sp - 96#64) ↦₆₄ u18) ∗
       ((sp - 88#64) ↦₆₄ u19) ∗
       ((sp - 80#64) ↦₆₄ u20) ∗
       ((sp - 72#64) ↦₆₄ u21) ∗
       ((sp - 64#64) ↦₆₄ u22) ∗
       ((sp - 56#64) ↦₆₄ u23) ∗
       ((sp - 48#64) ↦₆₄ u24) ∗
       ((sp - 40#64) ↦₆₄ u25) ∗
       ((sp - 32#64) ↦₆₄ u26) ∗
       ((sp - 24#64) ↦₆₄ u27) ∗
       ((sp - 16#64) ↦₆₄ u28) ∗
       ((sp - 8#64) ↦₆₄ u29) ⊢ stackFrameAt sp skbFrame := by
  rw [frame_eq]
  exact (sepConj_mono_right (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsToBytes_entails_memRegion_of_length hbs)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (pointsTo64_entails_memRegion _ _)))))))))))))))))))))))))))))))

theorem svt_eq (sp v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64) :
    SvT (sp - 4512#64) v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 =
      Sv sp v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 := by
  unfold SvT Sv
  rw [(show sp - 4512#64 + 4416#64 = sp - 96#64 by bv_omega),
    (show sp - 4512#64 + 4424#64 = sp - 88#64 by bv_omega),
    (show sp - 4512#64 + 4432#64 = sp - 80#64 by bv_omega),
    (show sp - 4512#64 + 4440#64 = sp - 72#64 by bv_omega),
    (show sp - 4512#64 + 4448#64 = sp - 64#64 by bv_omega),
    (show sp - 4512#64 + 4456#64 = sp - 56#64 by bv_omega),
    (show sp - 4512#64 + 4464#64 = sp - 48#64 by bv_omega),
    (show sp - 4512#64 + 4472#64 = sp - 40#64 by bv_omega),
    (show sp - 4512#64 + 4480#64 = sp - 32#64 by bv_omega),
    (show sp - 4512#64 + 4488#64 = sp - 24#64 by bv_omega),
    (show sp - 4512#64 + 4496#64 = sp - 16#64 by bv_omega),
    (show sp - 4512#64 + 4504#64 = sp - 8#64 by bv_omega)]

/-! ## Type bytes -/

def TBb (B : BitVec 64) (b : BitVec 8) : Nat → SepProp
  | 0 => emp
  | n + 1 => TBb B b n ∗ ((B + BitVec.ofNat 64 (64 * n + 9)) ↦₈ b)

def TBr (B : BitVec 64) (A : List (BitVec 8)) (C : Nat → List (BitVec 8)) : Nat → SepProp
  | 0 => emp
  | n + 1 => TBr B A C n ∗ ((B + BitVec.ofNat 64 (64 * n)) ↦ₛ A) ∗
      ((B + BitVec.ofNat 64 (64 * n + 10)) ↦ₛ C n)

theorem tb_split (B : BitVec 64) (A : List (BitVec 8)) (b : BitVec 8) (C : Nat → List (BitVec 8))
    (n : Nat) : TB B A b C n = TBb B b n ∗ TBr B A C n := by
  induction n with
  | zero => simp [TB, TBb, TBr]
  | succ n ih =>
    simp only [TB, TBb, TBr, ih]
    ac_rfl

theorem tbb_by (S : BitVec 64) (b : BitVec 8) : TBb (S + 128#64) b 67 = By S b := by
  simp only [TBb, By, emp_sepConj, Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem chain_eq (st : List (BitVec 32)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sk : List (BitVec 8)) (hsk : sk.length = 32) :
    chainOut st (skIn layer tree kp sk) zerosL onesL 67 =
      (List.range 67).flatMap (fun i => preA layer tree ++ [(5#32 : BitVec 32).extractLsb' 0 8] ++
        postC kp (BitVec.ofNat 32 i) 0#32 (prfV st layer tree kp sk i)) := by
  rw [chain_skIn st layer tree kp sk hsk]
  exact flatMap_range_congr 67 (fun c _ => blk_typ _ _ _ _ _ _ _)

theorem skres_eq (st : List (BitVec 32)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sk : List (BitVec 8)) :
    skRes st layer tree typ kp sk =
      (List.range 67).flatMap (fun i => preA layer tree ++ [typ.extractLsb' 0 8] ++
        postC kp (BitVec.ofNat 32 i) 0#32 (prfV st layer tree kp sk i)) := by
  unfold skRes
  exact flatMap_range_congr 67 (fun c _ => blk_typ _ _ _ _ _ _ _)

/-- The 67 blocks as type-byte cells and the rest. -/
theorem blocks_cells (B : BitVec 64) (st : List (BitVec 32)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (sk : List (BitVec 8)) (b : BitVec 8) :
    (B ↦ₛ (List.range 67).flatMap (fun i => preA layer tree ++ [b] ++
        postC kp (BitVec.ofNat 32 i) 0#32 (prfV st layer tree kp sk i))) =
      TBb B b 67 ∗ TBr B (preA layer tree) (fun i => postC kp (BitVec.ofNat 32 i) 0#32 (prfV st layer tree kp sk i)) 67 := by
  rw [tb_eq B (preA layer tree) b (fun i => postC kp (BitVec.ofNat 32 i) 0#32 (prfV st layer tree kp sk i))
    (preA_length _ _) (fun i => postC_length _ _ _ _ (prfV_length _ _ _ _ _ _)) 67, tb_split]

/-- The zeroed buffer as the loop and the tail see it. -/
theorem z67 (B : BitVec 64) (f : Nat → List (BitVec 8)) :
    Z B 67 = (B ↦ₛ (List.range 0).flatMap f) ∗
      ((B + BitVec.ofNat 64 (64 * 0)) ↦ₛ List.replicate (64 * (67 - 0)) 0#8) ∗
      ((B + 4288#64) ↦ₛ List.replicate 0 0#8) := by
  simp only [Z, List.range_zero, List.flatMap_nil, pointsToBytes_nil, emp_sepConj, Nat.mul_zero,
    BitVec.add_zero, Nat.sub_zero, Nat.reduceMul, Nat.reduceSub, memRegion_zero, sepConj_emp]
  simp only [List.replicate_zero,pointsToBytes_nil,sepConj_emp]

end Harness.Sha2.SkBlocks32
