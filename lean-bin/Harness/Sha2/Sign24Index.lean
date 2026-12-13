import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors24Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Shake.Sign16FTree
import Harness.Sha2.SignBits
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude

set_option maxRecDepth 32000 in
set_option maxHeartbeats 24000000 in
theorem selectIndex (s : State) (d : Info) (dp : BitVec 64) (i dig a : Nat) (len : Nat)
    (hA : a ≤ 14) (hD : dig < 2^a) (f : Fits i a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21cdd0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x18 : s.readReg64 (.gpr 18#5) = (s.sp + 4976#64))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 i)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 len)
    (next : ∀ t : State, t.pc = 0x234500#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 0#5) = (s.sp + 5040#64) →
      t.readReg64 (.gpr 1#5) = 0#64 →
      t.readReg64 (.gpr 2#5) = 192#64 →
      t.readReg64 (.gpr 30#5) = 0x21ce0c#64 →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (dig+i*2^a) →
      t.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (be32 ((BitVec.ofNat 32 (dig+i*2^a)).extractLsb' 8 8 ++ (BitVec.ofNat 32 (dig+i*2^a)).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8))) →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 dig → KeepRegsV [20#5, 21#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 224#64) ↦₆₄ dp) ∗
       ((s.sp + 176#64) ↦₃₂ (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8)))) ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗
       ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 240#64) ↦₆₄ BitVec.ofNat 64 i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 224#64) ↦₆₄ dp) ∗
       ((s.sp + 176#64) ↦₃₂ (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8)))) ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗ F) post := by
  have hcode := sign24_hasCode
  have dig32 : dig < 2^32 := Nat.lt_of_lt_of_le hD (Nat.pow_le_pow_right (by decide) (by omega))
  have hb := f.bound
  have hi := f.range (Nat.zero_le a)
  rw [Nat.sub_zero] at hi
  have hs : i*2^a < 2^32 := by omega
  have ht : dig+i*2^a < 2^32 := by omega
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z240 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  wp_sym_steps 4
  have aa : (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a)) &&& 133143986207#64)).toNat % 32 = a := by
    rw [BitVec.setWidth_and,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      show BitVec.setWidth 32 (133143986207#64) = 31#32 by rfl,BitVec.toNat_and,
      show (31#32).toNat = 2^5-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  rw [aa,Shake.Sign16.lsl_i i a hs (by omega)]
  wp_sym_steps 1
  rw [Shake.Fpk16.sw_ze,add32_val _ _ ht]
  wp_sym_steps 1
  rw [add_ult _ _ ht]
  simp only [Bool.false_eq_true,ite_false]
  wp_sym_steps 9
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try simp only [wp_norm]
    try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp only [wp_norm,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]; exact Signing.insertIndex _ _ _
  · simp [wp_norm] <;> first | assumption | exact Signing.extend dig32
  · simp [wp_norm] <;> first | assumption | exact Signing.extend dig32
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Sign24
