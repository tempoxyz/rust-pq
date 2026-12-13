import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Sibling
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors16Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.SignBits
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

set_option maxRecDepth 48000 in
set_option maxHeartbeats 38000000 in
theorem fill (s : State) (d : Info) (ti : Nat)
    (z4848 z4852 z4856 z4860 z4864 z4868 z4872 z4876 z4880 z4884 z4888 z4892 z4896 z4900 z4904 z4908 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2151a0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 4848#64))
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 ti)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 (be32 ((BitVec.ofNat 32 ti).extractLsb' 8 8 ++ (BitVec.ofNat 32 ti).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8)))) (vec8 : BitVec.truncate 64 (s.readVReg128 8#5) = (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8))))
    (next : ∀ (t : State) (b4848 b4852 b4856 b4860 b4864 b4868 b4872 b4876 b4880 b4884 b4888 b4892 b4896 b4900 b4904 b4908 : BitVec 32), t.pc = 0x21520c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 8#5) = (s.sp + 4912#64) →
      t.readReg64 (.gpr 9#5) = 48#64 →
      t.readReg64 (.gpr 19#5) = (s.sp + 4848#64) → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      b4848 = (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8) →
      b4852 = ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8) →
      b4856 = ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8) →
      b4860 = ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8) →
      b4864 = (0#8 ++ 0#8 ++ (BitVec.ofNat 32 ti).extractLsb' 24 8 ++ (BitVec.ofNat 32 ti).extractLsb' 16 8) →
      b4868 = ((BitVec.ofNat 32 ti).extractLsb' 8 8 ++ (BitVec.ofNat 32 ti).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8)) →
      b4872 = ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)) →
      b4876 = ((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) →
      b4880 = ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)) →
      b4884 = ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ 128#8 ++ 0#8) →
      b4888 = 0x0#32 →
      b4892 = 0x0#32 →
      b4896 = 0x0#32 →
      b4900 = 0x0#32 →
      b4904 = 0x0#32 →
      b4908 = 0x330#32 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4848#64) ↦₃₂ b4848) ∗
       ((s.sp + 4852#64) ↦₃₂ b4852) ∗
       ((s.sp + 4856#64) ↦₃₂ b4856) ∗
       ((s.sp + 4860#64) ↦₃₂ b4860) ∗
       ((s.sp + 4864#64) ↦₃₂ b4864) ∗
       ((s.sp + 4868#64) ↦₃₂ b4868) ∗
       ((s.sp + 4872#64) ↦₃₂ b4872) ∗
       ((s.sp + 4876#64) ↦₃₂ b4876) ∗
       ((s.sp + 4880#64) ↦₃₂ b4880) ∗
       ((s.sp + 4884#64) ↦₃₂ b4884) ∗
       ((s.sp + 4888#64) ↦₃₂ b4888) ∗
       ((s.sp + 4892#64) ↦₃₂ b4892) ∗
       ((s.sp + 4896#64) ↦₃₂ b4896) ∗
       ((s.sp + 4900#64) ↦₃₂ b4900) ∗
       ((s.sp + 4904#64) ↦₃₂ b4904) ∗
       ((s.sp + 4908#64) ↦₃₂ b4908) ∗
       ((s.sp + 112#64) ↦₃₂ ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))) ∗
       ((s.sp + 144#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 176#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 200#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4848#64) ↦₃₂ z4848) ∗
       ((s.sp + 4852#64) ↦₃₂ z4852) ∗
       ((s.sp + 4856#64) ↦₃₂ z4856) ∗
       ((s.sp + 4860#64) ↦₃₂ z4860) ∗
       ((s.sp + 4864#64) ↦₃₂ z4864) ∗
       ((s.sp + 4868#64) ↦₃₂ z4868) ∗
       ((s.sp + 4872#64) ↦₃₂ z4872) ∗
       ((s.sp + 4876#64) ↦₃₂ z4876) ∗
       ((s.sp + 4880#64) ↦₃₂ z4880) ∗
       ((s.sp + 4884#64) ↦₃₂ z4884) ∗
       ((s.sp + 4888#64) ↦₃₂ z4888) ∗
       ((s.sp + 4892#64) ↦₃₂ z4892) ∗
       ((s.sp + 4896#64) ↦₃₂ z4896) ∗
       ((s.sp + 4900#64) ↦₃₂ z4900) ∗
       ((s.sp + 4904#64) ↦₃₂ z4904) ∗
       ((s.sp + 4908#64) ↦₃₂ z4908) ∗
       ((s.sp + 112#64) ↦₃₂ ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))) ∗
       ((s.sp + 144#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 176#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 200#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗ F) post := by
  have hcode := sign16_hasCode
  wp_sym_steps 27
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

end Harness.Sha2.Sign16
