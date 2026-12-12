import Harness.Sha2.SkBlocks32Pro
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SkBlocks32
open Harness.Sha2.Kg32

arm64_proof_prelude

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem prep (s : State) (tree : BitVec 64) (kp : BitVec 32)
    (q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x226688#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h26 : s.readReg64 (.gpr 27#5) = tree)
    (h25 : s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 kp)
    (hnext : ∀ (s' : State) (c48 c56 c64 c72 c80 c88 c96 c104 : BitVec 64),
      s'.pc = 0x226724#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 28#5) = 0#64 → s'.readReg64 (.gpr 29#5) = 0#64 →
      BitVec.setWidth 8 (s'.readReg64 (.gpr 26#5)) = tree.extractLsb' 56 8 →
      BitVec.setWidth 8 (s'.readReg64 (.gpr 24#5)) = tree.extractLsb' 48 8 →
      BitVec.setWidth 8 (s'.readReg64 (.gpr 21#5)) = tree.extractLsb' 40 8 →
      BitVec.setWidth 8 (s'.readReg64 (.gpr 19#5)) = tree.extractLsb' 32 8 →
      BitVec.setWidth 8 (s'.readReg64 (.gpr 20#5)) = tree.extractLsb' 24 8 →
      BitVec.setWidth 8 (s'.readReg64 (.gpr 27#5)) = tree.extractLsb' 16 8 →
      BitVec.setWidth 8 (s'.readReg64 (.gpr 25#5)) = tree.extractLsb' 8 8 →
      BitVec.setWidth 8 (s'.readReg64 (.gpr 22#5)) = tree.extractLsb' 0 8 →
      BitVec.setWidth 8 c96 = kp.extractLsb' 24 8 →
      BitVec.setWidth 8 c48 = kp.extractLsb' 16 8 →
      BitVec.setWidth 8 c64 = kp.extractLsb' 8 8 →
      BitVec.setWidth 8 c80 = kp.extractLsb' 0 8 →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 48#64) ↦₆₄ c48) ∗ ((s.sp + 56#64) ↦₆₄ c56) ∗ ((s.sp + 64#64) ↦₆₄ c64) ∗
         ((s.sp + 72#64) ↦₆₄ c72) ∗ ((s.sp + 80#64) ↦₆₄ c80) ∗ ((s.sp + 88#64) ↦₆₄ c88) ∗
         ((s.sp + 96#64) ↦₆₄ c96) ∗ ((s.sp + 104#64) ↦₆₄ c104) ∗ Harness.Adrs.Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 48#64) ↦₆₄ q0) ∗ ((s.sp + 56#64) ↦₆₄ q1) ∗ ((s.sp + 64#64) ↦₆₄ q2) ∗ ((s.sp + 72#64) ↦₆₄ q3) ∗
       ((s.sp + 80#64) ↦₆₄ q4) ∗ ((s.sp + 88#64) ↦₆₄ q5) ∗ ((s.sp + 96#64) ↦₆₄ q6) ∗ ((s.sp + 104#64) ↦₆₄ q7) ∗
       Harness.Adrs.Tables ∗ F) post := by
  have hcode := skb_hasCode
  simp only [Harness.Adrs.Tables]
  wp_sym_steps 39
  refine hnext _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  rotate_left 12
  · simp [wp_norm]
  all_goals (try simp only [wp_norm]
             try simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
               List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run,
               Harness.Adrs.id_pure, Harness.Adrs.id_bind, List.range_succ, List.range_zero,
               List.nil_append, List.cons_append]
             try simp (config := {decide := true}) only [evalSimdDupScalar, getSimdLane, BitVec.toNat_ofNat, Nat.reduceMul, ite_true, ite_false]
             apply BitVec.eq_of_getLsbD_eq; intro i hi
             iterate 8 (rcases i with _ | i; · simp [
               Harness.Adrs.rev32_64_getElem, Harness.Adrs.rev64_getElem])
             omega)

end Harness.Sha2.SkBlocks32
