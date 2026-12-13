import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Sibling
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors24Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.SignBits
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude

set_option maxRecDepth 48000 in
set_option maxHeartbeats 38000000 in
theorem fill (s : State) (d : Info) (ti : Nat)
    (z4976 z4980 z4984 z4988 z4992 z4996 z5000 z5004 z5008 z5012 z5016 z5020 z5024 z5028 z5032 z5036 : BitVec 32) (u336 u344 u352 u360 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21ce0c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 ti)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (be32 ((BitVec.ofNat 32 ti).extractLsb' 8 8 ++ (BitVec.ofNat 32 ti).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8)))) (_vec8 : True)
    (next : ∀ (t : State) (b4976 b4980 b4984 b4988 b4992 b4996 b5000 b5004 b5008 b5012 b5016 b5020 b5024 b5028 b5032 b5036 : BitVec 32), t.pc = 0x21cea4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 8#5) = (s.sp + 5040#64) →
      t.readReg64 (.gpr 9#5) = 48#64 →
      t.readReg64 (.gpr 18#5) = (s.sp + 4976#64) → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      b4976 = (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8) →
      b4980 = ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8) →
      b4984 = ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8) →
      b4988 = ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8) →
      b4992 = (0#8 ++ 0#8 ++ (BitVec.ofNat 32 ti).extractLsb' 24 8 ++ (BitVec.ofNat 32 ti).extractLsb' 16 8) →
      b4996 = ((BitVec.ofNat 32 ti).extractLsb' 8 8 ++ (BitVec.ofNat 32 ti).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8)) →
      b5000 = ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)) →
      b5004 = ((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) →
      b5008 = ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)) →
      b5012 = ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) →
      b5016 = ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8)) →
      b5020 = ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ 128#8 ++ 0#8) →
      b5024 = 0x0#32 →
      b5028 = 0x0#32 →
      b5032 = 0x0#32 →
      b5036 = 0x370#32 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4976#64) ↦₃₂ b4976) ∗
       ((s.sp + 4980#64) ↦₃₂ b4980) ∗
       ((s.sp + 4984#64) ↦₃₂ b4984) ∗
       ((s.sp + 4988#64) ↦₃₂ b4988) ∗
       ((s.sp + 4992#64) ↦₃₂ b4992) ∗
       ((s.sp + 4996#64) ↦₃₂ b4996) ∗
       ((s.sp + 5000#64) ↦₃₂ b5000) ∗
       ((s.sp + 5004#64) ↦₃₂ b5004) ∗
       ((s.sp + 5008#64) ↦₃₂ b5008) ∗
       ((s.sp + 5012#64) ↦₃₂ b5012) ∗
       ((s.sp + 5016#64) ↦₃₂ b5016) ∗
       ((s.sp + 5020#64) ↦₃₂ b5020) ∗
       ((s.sp + 5024#64) ↦₃₂ b5024) ∗
       ((s.sp + 5028#64) ↦₃₂ b5028) ∗
       ((s.sp + 5032#64) ↦₃₂ b5032) ∗
       ((s.sp + 5036#64) ↦₃₂ b5036) ∗
       ((s.sp + 60#64) ↦₃₂ ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 64#64) ↦₆₄ (0x0#32 ++ 0x0#32)) ∗
       ((s.sp + 72#64) ↦₆₄ (0x370#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 120#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 144#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 336#64) ↦₆₄ (0x0#32 ++ 0x0#32)) ∗
       ((s.sp + 344#64) ↦₆₄ (0x370#32 ++ 0x0#32)) ∗
       ((s.sp + 352#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 360#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4976#64) ↦₃₂ z4976) ∗
       ((s.sp + 4980#64) ↦₃₂ z4980) ∗
       ((s.sp + 4984#64) ↦₃₂ z4984) ∗
       ((s.sp + 4988#64) ↦₃₂ z4988) ∗
       ((s.sp + 4992#64) ↦₃₂ z4992) ∗
       ((s.sp + 4996#64) ↦₃₂ z4996) ∗
       ((s.sp + 5000#64) ↦₃₂ z5000) ∗
       ((s.sp + 5004#64) ↦₃₂ z5004) ∗
       ((s.sp + 5008#64) ↦₃₂ z5008) ∗
       ((s.sp + 5012#64) ↦₃₂ z5012) ∗
       ((s.sp + 5016#64) ↦₃₂ z5016) ∗
       ((s.sp + 5020#64) ↦₃₂ z5020) ∗
       ((s.sp + 5024#64) ↦₃₂ z5024) ∗
       ((s.sp + 5028#64) ↦₃₂ z5028) ∗
       ((s.sp + 5032#64) ↦₃₂ z5032) ∗
       ((s.sp + 5036#64) ↦₃₂ z5036) ∗
       ((s.sp + 60#64) ↦₃₂ ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 64#64) ↦₆₄ (0x0#32 ++ 0x0#32)) ∗
       ((s.sp + 72#64) ↦₆₄ (0x370#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 120#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 144#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 336#64) ↦₆₄ u336) ∗
       ((s.sp + 344#64) ↦₆₄ u344) ∗
       ((s.sp + 352#64) ↦₆₄ u352) ∗
       ((s.sp + 360#64) ↦₆₄ u360) ∗ F) post := by
  have hcode := sign24_hasCode
  wp_sym_steps 38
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

end Harness.Sha2.Sign24
