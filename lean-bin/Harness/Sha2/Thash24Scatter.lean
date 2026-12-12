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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 18000000 in
theorem scatter (s : State) (ptr : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (o0 o1 o2 o3 o4 o5 o6 o8 o21 : BitVec 8) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2216fc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hv0 : s.readVReg128 0#5 = 0#64 ++ rev64 tree)
    (hv3 : s.readVReg128 3#5 = be32 w2 ++ be32 w2 ++ be32 w2 ++ be32 kp)
    (hv2 : s.readVReg128 2#5 = 0#64 ++ be32 w3 ++ be32 w2)
    (hv4 : s.readVReg128 4#5 = 0xfffffff0fffffff8#64 ++ 0x00000000ffffffe8#64)
    (hv5 : s.readVReg128 5#5 = be32 kp ++ be32 kp ++ be32 kp ++ typ)
    (hv1 : s.readVReg128 1#5 = 0xfffffff0fffffff8#64 ++ 0#64)
    (hx8 : s.readReg64 (.gpr 8#5) = 0#64)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.setWidth 64 (be32 w3))
    (hx10 : s.readReg64 (.gpr 10#5) = 22#64)
    (hx23 : s.readReg64 (.gpr 23#5) = ptr)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 layer)
    (next : ∀ (t : State) (b0 b1 b2 b3 b4 b5 b6 b8 b21 : BitVec 8),
      b0 = layer.extractLsb' 0 8 →
      b1 = tree.extractLsb' 56 8 →
      b2 = tree.extractLsb' 48 8 →
      b3 = tree.extractLsb' 40 8 →
      b4 = tree.extractLsb' 32 8 →
      b5 = tree.extractLsb' 24 8 →
      b6 = tree.extractLsb' 16 8 →
      b8 = tree.extractLsb' 0 8 →
      b21 = w3.extractLsb' 0 8 →
      t.pc = 0x221778#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readVReg128 0#5 = (be32 w3 >>> 16) ++ (be32 w3 >>> 8) ++ be32 w3 ++ (be32 w2 >>> 24) →
      t.readReg64 (.gpr 10#5) = 22#64 →
      t.readReg64 (.gpr 11#5) = ptr →
      t.readReg64 (.gpr 12#5) = (ptr + 5#64) →
      t.readReg64 (.gpr 13#5) = rev64 tree >>> 48 →
      t.readReg64 (.gpr 14#5) = ptr →
      t.readReg64 (.gpr 15#5) = w2.extractLsb' 8 8 ++ w2.extractLsb' 16 8 ++ w2.extractLsb' 24 8 ++ kp.extractLsb' 0 8 ++ kp.extractLsb' 8 8 ++ kp.extractLsb' 16 8 ++ kp.extractLsb' 24 8 ++ typ.extractLsb' 0 8 →
      t.readReg64 (.gpr 24#5) = 22#64 →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ 22#64) ∗
       (ptr ↦₈ b0) ∗
       ((ptr + 1#64) ↦₈ b1) ∗
       ((ptr + 2#64) ↦₈ b2) ∗
       ((ptr + 3#64) ↦₈ b3) ∗
       ((ptr + 4#64) ↦₈ b4) ∗
       ((ptr + 5#64) ↦₈ b5) ∗
       ((ptr + 6#64) ↦₈ b6) ∗
       ((ptr + 8#64) ↦₈ b8) ∗
       ((ptr + 21#64) ↦₈ b21) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ 0#64) ∗
       (ptr ↦₈ o0) ∗
       ((ptr + 1#64) ↦₈ o1) ∗
       ((ptr + 2#64) ↦₈ o2) ∗
       ((ptr + 3#64) ↦₈ o3) ∗
       ((ptr + 4#64) ↦₈ o4) ∗
       ((ptr + 5#64) ↦₈ o5) ∗
       ((ptr + 6#64) ↦₈ o6) ∗
       ((ptr + 8#64) ↦₈ o8) ∗
       ((ptr + 21#64) ↦₈ o21) ∗ F) post := by
  have hcode := thash24_hasCode
  wp_sym_steps 31
  refine next _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Vec.tr8 layer
  · exact Vec.rb0 tree
  · exact Vec.rb1 tree
  · exact Vec.rb2 tree
  · exact Vec.rb3 tree
  · exact Vec.rb4 tree
  · exact Vec.rb5 tree
  · exact Vec.rb7 tree
  · exact Vec.w3b0 w3
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false]
    clear next hcode hv0 hv3 hv2 hv4 hv5 hv1 hx8 hx9 hx10 hx23 hx24 hpc hrun hal
    try simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, Id.run,
      id_pure, id_bind,
      Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    lanes2
  · simpa only [wp_norm] using hx10
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]
    clear next hcode hv0 hv3 hv2 hv4 hv5 hv1 hx8 hx9 hx10 hx23 hx24 hpc hrun hal
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run,
      id_pure, id_bind, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    lanes2
    try simp only [wp_norm]
    simp only [be32]
    lanes2
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Thash24
