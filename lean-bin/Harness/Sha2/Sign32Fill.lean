import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Sibling
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.SignBits
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

set_option maxRecDepth 48000 in
set_option maxHeartbeats 38000000 in
theorem fill (s : State) (d : Info) (ti : Nat)
    (z616 z620 z624 z628 z632 z636 z640 z644 z648 z652 z656 z660 z664 z668 z672 z676 : BitVec 32) (u224 u232 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223a14#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 ti)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (be32 ((BitVec.ofNat 32 ti).extractLsb' 8 8 ++ (BitVec.ofNat 32 ti).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8)))) (vec8 : BitVec.truncate 64 (s.readVReg128 8#5) = (((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ (d.sk.getD 24 0#8) ++ (d.sk.getD 25 0#8)) ++ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))))
    (next : ∀ (t : State) (b616 b620 b624 b628 b632 b636 b640 b644 b648 b652 b656 b660 b664 b668 b672 b676 : BitVec 32), t.pc = 0x223aa0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 8#5) = (s.sp + 680#64) →
      t.readReg64 (.gpr 9#5) = 48#64 →
      t.readReg64 (.gpr 17#5) = (s.sp + 616#64) → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      b616 = (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8) →
      b620 = ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8) →
      b624 = ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8) →
      b628 = ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8) →
      b632 = (0#8 ++ 0#8 ++ (BitVec.ofNat 32 ti).extractLsb' 24 8 ++ (BitVec.ofNat 32 ti).extractLsb' 16 8) →
      b636 = ((BitVec.ofNat 32 ti).extractLsb' 8 8 ++ (BitVec.ofNat 32 ti).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8)) →
      b640 = ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)) →
      b644 = ((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) →
      b648 = ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)) →
      b652 = ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) →
      b656 = ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8)) →
      b660 = ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ (d.sk.getD 24 0#8) ++ (d.sk.getD 25 0#8)) →
      b664 = ((d.sk.getD 26 0#8) ++ (d.sk.getD 27 0#8) ++ (d.sk.getD 28 0#8) ++ (d.sk.getD 29 0#8)) →
      b668 = ((d.sk.getD 30 0#8) ++ (d.sk.getD 31 0#8) ++ 128#8 ++ 0#8) →
      b672 = 0x0#32 →
      b676 = 0x3b0#32 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 616#64) ↦₃₂ b616) ∗
       ((s.sp + 620#64) ↦₃₂ b620) ∗
       ((s.sp + 624#64) ↦₃₂ b624) ∗
       ((s.sp + 628#64) ↦₃₂ b628) ∗
       ((s.sp + 632#64) ↦₃₂ b632) ∗
       ((s.sp + 636#64) ↦₃₂ b636) ∗
       ((s.sp + 640#64) ↦₃₂ b640) ∗
       ((s.sp + 644#64) ↦₃₂ b644) ∗
       ((s.sp + 648#64) ↦₃₂ b648) ∗
       ((s.sp + 652#64) ↦₃₂ b652) ∗
       ((s.sp + 656#64) ↦₃₂ b656) ∗
       ((s.sp + 660#64) ↦₃₂ b660) ∗
       ((s.sp + 664#64) ↦₃₂ b664) ∗
       ((s.sp + 668#64) ↦₃₂ b668) ∗
       ((s.sp + 672#64) ↦₃₂ b672) ∗
       ((s.sp + 676#64) ↦₃₂ b676) ∗
       ((s.sp + 76#64) ↦₃₂ ((d.sk.getD 30 0#8) ++ (d.sk.getD 31 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 80#64) ↦₆₄ (0x3b0#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 26 0#8) ++ (d.sk.getD 27 0#8) ++ (d.sk.getD 28 0#8) ++ (d.sk.getD 29 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 124#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 132#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 224#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 232#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 616#64) ↦₃₂ z616) ∗
       ((s.sp + 620#64) ↦₃₂ z620) ∗
       ((s.sp + 624#64) ↦₃₂ z624) ∗
       ((s.sp + 628#64) ↦₃₂ z628) ∗
       ((s.sp + 632#64) ↦₃₂ z632) ∗
       ((s.sp + 636#64) ↦₃₂ z636) ∗
       ((s.sp + 640#64) ↦₃₂ z640) ∗
       ((s.sp + 644#64) ↦₃₂ z644) ∗
       ((s.sp + 648#64) ↦₃₂ z648) ∗
       ((s.sp + 652#64) ↦₃₂ z652) ∗
       ((s.sp + 656#64) ↦₃₂ z656) ∗
       ((s.sp + 660#64) ↦₃₂ z660) ∗
       ((s.sp + 664#64) ↦₃₂ z664) ∗
       ((s.sp + 668#64) ↦₃₂ z668) ∗
       ((s.sp + 672#64) ↦₃₂ z672) ∗
       ((s.sp + 676#64) ↦₃₂ z676) ∗
       ((s.sp + 76#64) ↦₃₂ ((d.sk.getD 30 0#8) ++ (d.sk.getD 31 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 80#64) ↦₆₄ (0x3b0#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 26 0#8) ++ (d.sk.getD 27 0#8) ++ (d.sk.getD 28 0#8) ++ (d.sk.getD 29 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 124#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 132#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 224#64) ↦₆₄ u224) ∗
       ((s.sp + 232#64) ↦₆₄ u232) ∗ F) post := by
  have hcode := sign32_hasCode
  wp_sym_steps 35
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
  all_goals try rfl
  · rw [BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
    exact Signing.upper _
  · exact Signing.undo _
  all_goals simp only [Signing.low,Signing.high]

end Harness.Sha2.Sign32
