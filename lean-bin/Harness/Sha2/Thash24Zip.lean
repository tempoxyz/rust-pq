import Harness.Sha2.Thash24Code
import Harness.Sha2.Kg24Ref
import Harness.Sha2.Kg24Specs
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Thash24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxRecDepth 48000 in
set_option maxHeartbeats 16000000 in
theorem zip_lanes (s : State) (ptr tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2216b4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hv0 : s.readVReg128 0#5 = ((rev64 tree >>> 40) ++ (rev64 tree >>> 32)))
    (hv1 : s.readVReg128 1#5 = ((rev64 tree >>> 24) ++ (rev64 tree >>> 16)))
    (hv3 : s.readVReg128 3#5 = ((rev64 tree >>> 8) ++ rev64 tree))
    (hv4 : s.readVReg128 4#5 = ((rev64 tree >>> 56) ++ (rev64 tree >>> 48)))
    (hv2 : s.readVReg128 2#5 = 0#64 ++ be32 w2 ++ be32 kp)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.zeroExtend 64 typ ||| BitVec.zeroExtend 64 kp <<< 32)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.setWidth 64 (be32 w3))
    (next : ∀ t : State, t.pc = 0x2216fc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readVReg128 0#5 = 0#64 ++ rev64 tree →
      t.readVReg128 3#5 = be32 w2 ++ be32 w2 ++ be32 w2 ++ be32 kp →
      t.readVReg128 2#5 = 0#64 ++ be32 w3 ++ be32 w2 →
      t.readVReg128 4#5 = 0xfffffff0fffffff8#64 ++ 0x00000000ffffffe8#64 →
      t.readVReg128 5#5 = be32 kp ++ be32 kp ++ be32 kp ++ typ →
      t.readVReg128 1#5 = 0xfffffff0fffffff8#64 ++ 0#64 →
      t.readReg64 (.gpr 8#5) = 0#64 →
      t.readReg64 (.gpr 9#5) = BitVec.setWidth 64 (be32 w3) →
      t.readReg64 (.gpr 10#5) = 22#64 →
      t.readReg64 (.gpr 23#5) = ptr →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 24#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (Tab2 ∗
       ((s.sp + 8#64) ↦₆₄ 22#64) ∗
       ((s.sp + 16#64) ↦₆₄ ptr) ∗
       ((s.sp + 24#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Tab2 ∗
       ((s.sp + 8#64) ↦₆₄ 22#64) ∗
       ((s.sp + 16#64) ↦₆₄ ptr) ∗
       ((s.sp + 24#64) ↦₆₄ 0#64) ∗ F) post := by
  have hcode := thash24_hasCode
  simp only [Tab2] at next ⊢
  wp_sym_steps 18
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false, hv0]
    clear next hcode hv0 hv1 hv2 hv3 hv4 hx8 hx9 hpc hrun hal
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run,
      id_pure, id_bind, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    lanes
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false, hv3]
    clear next hcode hv0 hv1 hv2 hv3 hv4 hx8 hx9 hpc hrun hal
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, Id.run,
      id_pure, id_bind,
      Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    lanes
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false, hv2]
    clear next hcode hv0 hv1 hv2 hv3 hv4 hx8 hx9 hpc hrun hal
    simp only [
      Nat.reduceAdd]
    lanes
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false, hv4]
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false]
    clear next hcode hv0 hv1 hv2 hv3 hv4 hx8 hx9 hpc hrun hal
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, Id.run,
      id_pure, id_bind,
      Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    lanes
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, ite_true, ite_false, hv1]
  · simp [wp_norm]
  · simpa only [wp_norm] using hx9
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Thash24
