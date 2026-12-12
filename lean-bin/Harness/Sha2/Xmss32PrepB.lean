import Harness.Sha2.Xmss32PrepA
import Harness.Sha2.ThashVals16Vec2
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xmss32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.ThashVals16
arm64_proof_prelude

private theorem inserted (h i : BitVec 32) :
    (BitVec.setWidth 128 h &&& 340282366920938463444927863362353627135#128 |||
        BitVec.setWidth 128 i <<< 32).extractLsb' 0 32 = h ∧
    (BitVec.setWidth 128 h &&& 340282366920938463444927863362353627135#128 |||
        BitVec.setWidth 128 i <<< 32).extractLsb' 32 32 = i := by
  constructor <;> bv_slice

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem prepB (s : State) (t : BitVec 64) (layer h i : BitVec 32)
    (old p0 p9 : BitVec 8) (p10 p12 : BitVec 16) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227198#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = 0x200000#64)
    (x9 : s.readReg64 (.gpr 9#5) = 128#64)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 layer)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 i)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 h)
    (v0 : s.readVReg128 0#5 = (t >>> 40) ++ (t >>> 32))
    (v1 : s.readVReg128 1#5 = (t >>> 24) ++ (t >>> 16))
    (v2 : s.readVReg128 2#5 = (t >>> 8) ++ t)
    (v3 : s.readVReg128 3#5 = (t >>> 56) ++ (t >>> 48))
    (next : ∀ sf : State, sf.pc = 0x2271ec#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readVReg128 0#5 = 0#64 ++ t →
      sf.readVReg128 1#5 = be32 h ++ be32 h ++ be32 h ++ be32 h →
      sf.readVReg128 2#5 = be32 i ++ be32 i ++ be32 i ++ be32 i →
      sf.readVReg128 3#5 = 0xffffffe8fffffff0#64 ++ 0xfffffff800000000#64 →
      sf.readReg64 (.gpr 0#5) = (s.sp + 160#64) →
      sf.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 20#5) →
      sf.readReg64 (.gpr 2#5) = (s.sp + 32#64) →
      sf.readReg64 (.gpr 3#5) = 128#64 →
      sf.readReg64 (.gpr 4#5) = 0#64 →
      sf.readReg64 (.gpr 10#5) = s.readReg64 (.gpr 10#5) →
      KeepRegs [19#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 118#64) ↦₈ 0x80#8) ∗
       ((s.sp + 32#64) ↦₈ layer.extractLsb' 0 8) ∗
       ((s.sp + 41#64) ↦₈ 2#8) ∗
       ((s.sp + 42#64) ↦₁₆ 0#16) ∗
       ((s.sp + 44#64) ↦₁₆ 0#16) ∗
       Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 118#64) ↦₈ old) ∗
       ((s.sp + 32#64) ↦₈ p0) ∗
       ((s.sp + 41#64) ↦₈ p9) ∗
       ((s.sp + 42#64) ↦₁₆ p10) ∗
       ((s.sp + 44#64) ↦₁₆ p12) ∗
       Tables ∗ F) post := by
  have hcode := xmss_hasCode
  simp only [Tables] at next ⊢
  wp_sym_steps 21
  apply next
  all_goals try (simp [wp_norm, hrun]; done)
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, rv_mem, ite_true, ite_false]
    try simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run,
      id_pure, id_bind, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    lanes
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, rv_mem, ite_true, ite_false]
    try simp (config := { decide := true }) only [evalSimdDupScalar,getSimdLane,ite_true,ite_false]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, Id.run, id_pure, id_bind, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    lanes
    simp only [BitVec.ushiftRight_zero, byteswap32_eq_be32, (inserted h i).1]
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, rv_mem, ite_true, ite_false]
    try simp (config := { decide := true }) only [evalSimdDupScalar,getSimdLane,ite_true,ite_false]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, Id.run, id_pure, id_bind, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    lanes
    simp only [BitVec.ushiftRight_zero, byteswap32_eq_be32, (inserted h i).2]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Xmss32
