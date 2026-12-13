import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg16Load
import Harness.Sha2.HMsg16Rounds
import Harness.Sha2.ThashVals16NeonA
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

private theorem expand (x : BitVec 128) :
    (BitVec.setWidth 128 (BitVec.setWidth 64 x &&& 65535#64) |||
     BitVec.setWidth 128 (BitVec.setWidth 64 x >>> 16 &&& 65535#64) <<< 32 |||
     BitVec.setWidth 128 (BitVec.setWidth 64 x >>> 32 &&& 65535#64) <<< 64 |||
     BitVec.setWidth 128 (BitVec.setWidth 64 x >>> 48 &&& 65535#64) <<< 96) &&&
       20203181445841325826244859658495#128 =
      BitVec.zeroExtend 32 (x.extractLsb' 48 8) ++ BitVec.zeroExtend 32 (x.extractLsb' 32 8) ++
      BitVec.zeroExtend 32 (x.extractLsb' 16 8) ++ BitVec.zeroExtend 32 (x.extractLsb' 0 8) := by bv_slice

set_option maxHeartbeats 68000000 in
set_option maxRecDepth 8000 in
theorem columns (s : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) (z40 z44 : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21561c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x15 : s.readReg64 (.gpr 15#5) = 0x1244652#64)
    (x16 : s.readReg64 (.gpr 16#5) = 0x124465a#64)
    (x8 : s.readReg64 (.gpr 8#5) = 0x200000#64)
    (x5 : s.readReg64 (.gpr 5#5) = 48#64)
    (q5 : s.readVReg128 5#5 = 0x36003600360036#128)
    (q6 : s.readVReg128 6#5 = 0x10000000180000001000000018#128)
    (next : ∀ t : State, t.pc = 0x2156dc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 0#5) = BitVec.zeroExtend 64 b5 →
      t.readReg64 (.gpr 1#5) = BitVec.zeroExtend 64 b4 →
      t.readReg64 (.gpr 2#5) = BitVec.zeroExtend 64 b3 →
      t.readReg64 (.gpr 3#5) = BitVec.zeroExtend 64 b2 →
      t.readReg64 (.gpr 4#5) = BitVec.zeroExtend 64 b1 →
      t.readReg64 (.gpr 10#5) = BitVec.zeroExtend 64 b13 →
      t.readReg64 (.gpr 11#5) = BitVec.zeroExtend 64 b12 →
      t.readReg64 (.gpr 12#5) = BitVec.zeroExtend 64 b11 →
      t.readReg64 (.gpr 13#5) = BitVec.zeroExtend 64 b10 →
      t.readReg64 (.gpr 14#5) = BitVec.zeroExtend 64 b9 →
      t.readReg64 (.gpr 15#5) = BitVec.zeroExtend 64 b0 →
      t.readReg64 (.gpr 16#5) = BitVec.zeroExtend 64 b8 →
      t.readReg64 (.gpr 17#5) = BitVec.zeroExtend 64 b7 →
      t.readReg64 (.gpr 18#5) = BitVec.zeroExtend 64 b6 →
      KeepRegsV [5#5, 20#5, 22#5] s t →
      t.readVReg128 0#5 = ((BitVec.zeroExtend 32 (b13 ^^^ 0x36#8)) ++ (BitVec.zeroExtend 32 (b9 ^^^ 0x36#8)) ++ (BitVec.zeroExtend 32 (b5 ^^^ 0x36#8)) ++ (BitVec.zeroExtend 32 (b1 ^^^ 0x36#8))) →
      t.readVReg128 1#5 = ((BitVec.zeroExtend 32 (b14 ^^^ 0x36#8)) ++ (BitVec.zeroExtend 32 (b11 ^^^ 0x36#8)) ++ (BitVec.zeroExtend 32 (b6 ^^^ 0x36#8)) ++ (BitVec.zeroExtend 32 (b3 ^^^ 0x36#8))) →
      t.readVReg128 2#5 = ((BitVec.zeroExtend 32 (b15 ^^^ 0x36#8)) ++ (BitVec.zeroExtend 32 (b10 ^^^ 0x36#8)) ++ (BitVec.zeroExtend 32 (b7 ^^^ 0x36#8)) ++ (BitVec.zeroExtend 32 (b2 ^^^ 0x36#8))) →
      t.readVReg128 3#5 = ((BitVec.zeroExtend 32 (b12 ^^^ 0x36#8)) ++ (BitVec.zeroExtend 32 (b8 ^^^ 0x36#8)) ++ (BitVec.zeroExtend 32 (b4 ^^^ 0x36#8)) ++ (BitVec.zeroExtend 32 (b0 ^^^ 0x36#8))) →
      t.readVReg128 5#5 = 0x18000000100000001800000010#128 →
      t.readVReg128 6#5 = 0x10000000180000001000000018#128 →
      SepWP Harness.Text.textProg target t
      ((0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ((s.sp + 64#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 72#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ShiftTables ∗
       ((s.sp + 40#64) ↦₃₂ BitVec.zeroExtend 32 b14) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.zeroExtend 32 b15) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((0x1244652#64 ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) ∗
       ((s.sp + 64#64) ↦₆₄ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)) ∗
       ((s.sp + 72#64) ↦₆₄ (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8)) ∗
       ShiftTables ∗
       ((s.sp + 40#64) ↦₃₂ z40) ∗
       ((s.sp + 44#64) ↦₃₂ z44) ∗ F) post := by
  have hcode := prfMsg16_hasCode
  simp only [ShiftTables,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.reduceAdd,sepConj_assoc] at next ⊢
  wp_sym_steps 48
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  refine ⟨fun r h => ?_,trivial,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  all_goals simp (config := { decide := true }) only [ThashVals16.rv_w, ThashVals16.rv_r64, ThashVals16.rv_pc, ThashVals16.rv_mem, ite_true, ite_false, q5,q6]
  all_goals try rfl
  all_goals simp (config := { decide := true }) only [evalSimdDupScalar, getSimdLane,
    ite_true,BitVec.reduceToNat,Nat.reduceShiftRight,Nat.reduceMul]
  all_goals
    clear next hcode hrun hpc hal
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', Id.run]
    simp only [List.forIn_cons, List.forIn_nil, pure_bind, bind_pure, Nat.reduceAdd, Nat.reduceMul]
    try simp only [show ∀ n (v : BitVec n), (pure v : Id (BitVec n)) = v from fun _ _ => rfl]
    try simp only [BitVec.shiftLeft_zero,BitVec.ushiftRight_zero,BitVec.zero_or]
    rw [show (1#128 <<< 8) - 1#128 = 255#128 by rfl,expand]
    congr 4 <;> bv_slice


end Harness.Sha2.PrfMsg16
