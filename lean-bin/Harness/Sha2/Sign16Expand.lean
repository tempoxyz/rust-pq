import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Kg16Specs
import Harness.Sha2.ThashVals16NeonA
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16 Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxRecDepth 28000 in
set_option maxHeartbeats 32000000 in
theorem expand (s : State) (tree : BitVec 64) (kp : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214a18#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 kp)
    (next : ∀ t : State, t.pc = 0x214a70#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = 0#64 →
      t.readReg64 (.gpr 23#5) = 0#64 →
      t.readReg64 (.gpr 22#5) = 128#64 →
      t.readReg64 (.gpr 21#5) = 3#64 →
      t.readReg64 (.gpr 25#5) = 5#64 →
      t.readReg64 (.gpr 19#5) = 48#64 →
      t.readVReg128 0#5 = 0xffffffffffffffff#64 ++ 0x3830282018100800#64 →
      t.readVReg128 2#5 = ((rev64 tree) >>> 8) ++ ((rev64 tree) >>> 0) →
      t.readVReg128 3#5 = ((rev64 tree) >>> 24) ++ ((rev64 tree) >>> 16) →
      t.readVReg128 4#5 = ((rev64 tree) >>> 40) ++ ((rev64 tree) >>> 32) →
      t.readVReg128 5#5 = ((rev64 tree) >>> 56) ++ ((rev64 tree) >>> 48) →
      t.readVReg128 1#5 = 0#64 ++ (BitVec.truncate 16 (be32 kp >>> 24)) ++ (BitVec.truncate 16 (be32 kp >>> 16)) ++ (BitVec.truncate 16 (be32 kp >>> 8)) ++ (BitVec.truncate 16 (be32 kp >>> 0)) →
      KeepRegsV [24#5, 26#5, 27#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 216#64) ↦₆₄ tree) ∗
       ((s.sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 112#64) ↦₆₄ 0x3830282018100800#64) ∗
       ((s.sp + 120#64) ↦₆₄ 0xffffffffffffffff#64) ∗
       ((s.sp + 128#64) ↦₆₄ 0x0#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
       ((s.sp + 144#64) ↦₆₄ 0xfffffffffffffff0#64) ∗
       ((s.sp + 152#64) ↦₆₄ 0xffffffffffffffe8#64) ∗
       ((s.sp + 160#64) ↦₆₄ 0xffffffffffffffe0#64) ∗
       ((s.sp + 168#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
       ((s.sp + 176#64) ↦₆₄ 0xffffffffffffffd0#64) ∗
       ((s.sp + 184#64) ↦₆₄ 0xffffffffffffffc8#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 216#64) 8 ∗
       ((s.sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 112#64) ↦₆₄ 0x3830282018100800#64) ∗
       ((s.sp + 120#64) ↦₆₄ 0xffffffffffffffff#64) ∗
       ((s.sp + 128#64) ↦₆₄ 0x0#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
       ((s.sp + 144#64) ↦₆₄ 0xfffffffffffffff0#64) ∗
       ((s.sp + 152#64) ↦₆₄ 0xffffffffffffffe8#64) ∗
       ((s.sp + 160#64) ↦₆₄ 0xffffffffffffffe0#64) ∗
       ((s.sp + 168#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
       ((s.sp + 176#64) ↦₆₄ 0xffffffffffffffd0#64) ∗
       ((s.sp + 184#64) ↦₆₄ 0xffffffffffffffc8#64) ∗ F) post := by
  have hcode := sign16_hasCode
  rw [memRegion_eight,sepExists_sepConj_left]
  refine SepWP.exists_elim fun old => ?_
  wp_sym_steps 22
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false]
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false]
    rw [BitVec.ushiftRight_zero];exact Vec.ush2d0 (rev64 tree) 8
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false]
    rw [Vec.ush2d];try rfl
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false]
    rw [Vec.ush2d];try rfl
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false]
    rw [Vec.ush2d];try rfl
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false]
    clear next hcode hpc hrun hal x21 x27
    rw [Vec.rvbe]
    generalize be32 kp = k
    simp only [List.foldl_cons,List.foldl_nil,List.range_succ,List.range_zero,List.nil_append,List.cons_append,
      Nat.reduceMul,Nat.reduceAdd]
    bv_slice
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Sign16
