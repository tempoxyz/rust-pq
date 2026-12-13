import Harness.Sha2.Fors32Code
import Harness.Sha2.FBatch32Ok
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors32Lanes
import Harness.Sha2.ThashVals16NeonA
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.FTreeReverse
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors32
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32 Harness.Sha2.FBatch32 Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem lanesB (s : State) (d : Info) (out : BitVec 64) (h i : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224b70#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 160#64))
    (x1 : s.readReg64 (.gpr 1#5) = d.seed)
    (x2 : s.readReg64 (.gpr 2#5) = (s.sp + 32#64))
    (x8 : s.readReg64 (.gpr 8#5) = 0x200000#64)
    (x9 : s.readReg64 (.gpr 9#5) = 0x200000#64)
    (x10 : s.readReg64 (.gpr 10#5) = (s.sp + 33#64))
    (x19 : s.readReg64 (.gpr 19#5) = d.seed)
    (x21 : s.readReg64 (.gpr 21#5) = 0#64)
    (x22 : s.readReg64 (.gpr 22#5) = out)
    (x23 : s.readReg64 (.gpr 23#5) = (s.sp + 32#64))
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 h)
    (v0 : s.readVReg128 0#5 = 0#64 ++ d.kp ++ 3#32)
    (v1 : s.readVReg128 1#5 = 0#64 ++ d.kp ++ d.kp)
    (v2 : s.readVReg128 2#5 = ((rev64 d.tree) >>> 40) ++ ((rev64 d.tree) >>> 32))
    (v3 : s.readVReg128 3#5 = ((rev64 d.tree) >>> 24) ++ ((rev64 d.tree) >>> 16))
    (v4 : s.readVReg128 4#5 = (be32 i >>> 24) ++ (be32 i >>> 16) ++ (be32 i >>> 8) ++ be32 i)
    (v5 : s.readVReg128 5#5 = ((rev64 d.tree) >>> 8) ++ (rev64 d.tree))
    (v6 : s.readVReg128 6#5 = ((rev64 d.tree) >>> 56) ++ ((rev64 d.tree) >>> 48))
    (next : ∀ (t : State) (b32 b49 b50 b53 b118 : BitVec 8), t.pc = 0x224bcc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 0#5) = (s.sp + 160#64) →
      t.readReg64 (.gpr 1#5) = d.seed →
      t.readReg64 (.gpr 2#5) = (s.sp + 32#64) →
      t.readReg64 (.gpr 3#5) = 128#64 →
      t.readReg64 (.gpr 4#5) = 0#64 →
      t.readReg64 (.gpr 22#5) = out →
      t.readReg64 (.gpr 10#5) = (s.sp + 33#64) →
      t.readReg64 (.gpr 23#5) = (s.sp + 32#64) →
      t.readVReg128 0#5 = be32 d.kp ++ be32 d.kp ++ be32 d.kp ++ 3#32 →
      t.readVReg128 1#5 = be32 h ++ be32 h ++ be32 h ++ be32 d.kp →
      t.readVReg128 2#5 = 0#64 ++ rev64 d.tree →
      t.readVReg128 3#5 = 0xfffffff0fffffff8#64 ++ 0x00000000ffffffe8#64 →
      t.readVReg128 4#5 = 0#64 ++ ((be32 i >>> 24)).extractLsb' 0 16 ++ ((be32 i >>> 16)).extractLsb' 0 16 ++ ((be32 i >>> 8)).extractLsb' 0 16 ++ (be32 i).extractLsb' 0 16 →
      t.readVReg128 5#5 = 0xfffffff0fffffff8#64 ++ 0#64 →
      KeepRegs [27#5, 28#5] s t →
      b32 = 0#8 →
      b49 = (h).extractLsb' 0 8 →
      b50 = (i).extractLsb' 24 8 →
      b53 = (i).extractLsb' 0 8 →
      b118 = 0x80#8 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 32#64) ↦₈ b32) ∗
       ((s.sp + 49#64) ↦₈ b49) ∗
       ((s.sp + 50#64) ↦₈ b50) ∗
       ((s.sp + 53#64) ↦₈ b53) ∗
       ((s.sp + 118#64) ↦₈ b118) ∗
       Tables ∗
       Tab2 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 32#64) 1 ∗
       memRegion (s.sp + 49#64) 1 ∗
       memRegion (s.sp + 50#64) 1 ∗
       memRegion (s.sp + 53#64) 1 ∗
       memRegion (s.sp + 118#64) 1 ∗
       Tables ∗
       Tab2 ∗ F) post := by
  have hcode := fors32_hasCode
  simp only [Tables,Tab2,sepConj_assoc] at next ⊢
  simp only [memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z118 => ?_
  refine SepWP.exists_elim fun z53 => ?_
  refine SepWP.exists_elim fun z50 => ?_
  refine SepWP.exists_elim fun z49 => ?_
  refine SepWP.exists_elim fun z32 => ?_
  wp_sym_steps 23
  refine next _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false,v0]
    clear next hcode hpc hrun hal x0 x1 x2 x8 x9 x10 x19 x21 x22 x23 x24 v0 v1 v2 v3 v4 v5 v6 z32 z49 z50 z53 z118
    try simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, Id.run,
      id_pure, id_bind,
      Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    try lanes2
    simp only [be32];bv_slice
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false,v1]
    clear next hcode hpc hrun hal x0 x1 x2 x8 x9 x10 x19 x21 x22 x23 x24 v0 v1 v2 v3 v4 v5 v6 z32 z49 z50 z53 z118
    try simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, Id.run,
      id_pure, id_bind,
      Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    try lanes2
    simp only [be32];bv_slice
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false,v2]
    clear next hcode hpc hrun hal x0 x1 x2 x8 x9 x10 x19 x21 x22 x23 x24 v0 v1 v2 v3 v4 v5 v6 z32 z49 z50 z53 z118
    try simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run,
      id_pure, id_bind, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    try lanes2
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,rv_mem,ite_true,ite_false]
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false,v4]
    clear next hcode hpc hrun hal x0 x1 x2 x8 x9 x10 x19 x21 x22 x23 x24 v0 v1 v2 v3 v4 v5 v6 z32 z49 z50 z53 z118
    try simp only [
      List.foldl_cons, List.foldl_nil,
      List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul, Nat.reduceAdd]
    try lanes2
    generalize be32 i = w; bv_slice
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,rv_mem,ite_true,ite_false]
  · refine ⟨fun j hj => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
  all_goals try rfl
  all_goals
    clear hcode next hpc hrun hal x0 x1 x2 x8 x9 x10 x19 x21 x22 x23 x24 v0 v1 v2 v3 v4 v5 v6 z32 z49 z50 z53 z118
    try simp (config := {decide := true}) only [evalSimdDupScalar,getSimdLane,ite_true,ite_false,BitVec.toNat_ofNat,Nat.reduceMod,Nat.reducePow,Nat.reduceShiftRight,Nat.reduceMul,
      show 1#128 <<< (16 : Nat) - 1#128 = 65535#128 from rfl]
    try simp only [List.foldl_cons,List.foldl_nil,List.range_succ,List.range_zero,
      List.nil_append,List.cons_append,Nat.reduceMul]
    try lanes2
    try simp only [be32]
    bv_slice

end Harness.Sha2.Fors32
