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

set_option maxRecDepth 42000 in
set_option maxHeartbeats 24000000 in
theorem narrow (s : State) (d : Info) (out : BitVec 64) (h i : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224be0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 160#64))
    (x1 : s.readReg64 (.gpr 1#5) = d.seed)
    (x2 : s.readReg64 (.gpr 2#5) = (s.sp + 32#64))
    (x3 : s.readReg64 (.gpr 3#5) = 128#64)
    (x4 : s.readReg64 (.gpr 4#5) = 0#64)
    (x22 : s.readReg64 (.gpr 22#5) = out)
    (x10 : s.readReg64 (.gpr 10#5) = (s.sp + 33#64))
    (x23 : s.readReg64 (.gpr 23#5) = (s.sp + 32#64))
    (x8 : s.readReg64 (.gpr 8#5) = rev64 d.tree)
    (v0 : s.readVReg128 0#5 = (be32 d.kp >>> 16) ++ (be32 d.kp >>> 8) ++ be32 d.kp ++ 3#32)
    (v1 : s.readVReg128 1#5 = (be32 h >>> 16) ++ (be32 h >>> 8) ++ be32 h ++ (be32 d.kp >>> 24))
    (v3 : s.readVReg128 3#5 = BitVec.setWidth 128 ((be32 i).extractLsb' 16 16))
    (v4 : s.readVReg128 4#5 = BitVec.setWidth 128 ((be32 i).extractLsb' 8 16))
    (next : ∀ (t : State) (b33 b34 b35 b36 b37 b38 b39 b40 b51 b52 : BitVec 8), t.pc = 0x224c30#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 0#5) = (s.sp + 160#64) →
      t.readReg64 (.gpr 1#5) = d.seed →
      t.readReg64 (.gpr 2#5) = (s.sp + 32#64) →
      t.readReg64 (.gpr 3#5) = 128#64 →
      t.readReg64 (.gpr 4#5) = 0#64 →
      t.readReg64 (.gpr 22#5) = out →
      t.readReg64 (.gpr 10#5) = (s.sp + 41#64) →
      t.readVReg128 0#5 = 0#64 ++ (((h).extractLsb' 8 8) ++ ((h).extractLsb' 16 8) ++ ((h).extractLsb' 24 8) ++ ((d.kp).extractLsb' 0 8) ++ ((d.kp).extractLsb' 8 8) ++ ((d.kp).extractLsb' 16 8) ++ ((d.kp).extractLsb' 24 8) ++ (3#8)) →
      KeepRegs [27#5, 28#5] s t →
      b33 = (d.tree).extractLsb' 56 8 →
      b34 = (d.tree).extractLsb' 48 8 →
      b35 = (d.tree).extractLsb' 40 8 →
      b36 = (d.tree).extractLsb' 32 8 →
      b37 = (d.tree).extractLsb' 24 8 →
      b38 = (d.tree).extractLsb' 16 8 →
      b39 = (d.tree).extractLsb' 8 8 →
      b40 = (d.tree).extractLsb' 0 8 →
      b51 = (i).extractLsb' 16 8 →
      b52 = (i).extractLsb' 8 8 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 33#64) ↦₈ b33) ∗
       ((s.sp + 34#64) ↦₈ b34) ∗
       ((s.sp + 35#64) ↦₈ b35) ∗
       ((s.sp + 36#64) ↦₈ b36) ∗
       ((s.sp + 37#64) ↦₈ b37) ∗
       ((s.sp + 38#64) ↦₈ b38) ∗
       ((s.sp + 39#64) ↦₈ b39) ∗
       ((s.sp + 40#64) ↦₈ b40) ∗
       ((s.sp + 51#64) ↦₈ b51) ∗
       ((s.sp + 52#64) ↦₈ b52) ∗
       Tables ∗
       Tab2 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 33#64) 1 ∗
       memRegion (s.sp + 34#64) 1 ∗
       memRegion (s.sp + 35#64) 1 ∗
       memRegion (s.sp + 36#64) 1 ∗
       memRegion (s.sp + 37#64) 1 ∗
       memRegion (s.sp + 38#64) 1 ∗
       memRegion (s.sp + 39#64) 1 ∗
       memRegion (s.sp + 40#64) 1 ∗
       memRegion (s.sp + 51#64) 1 ∗
       memRegion (s.sp + 52#64) 1 ∗
       Tables ∗
       Tab2 ∗ F) post := by
  have hcode := fors32_hasCode
  simp only [Tables,Tab2,sepConj_assoc] at next ⊢
  simp only [memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z52 => ?_
  refine SepWP.exists_elim fun z51 => ?_
  refine SepWP.exists_elim fun z40 => ?_
  refine SepWP.exists_elim fun z39 => ?_
  refine SepWP.exists_elim fun z38 => ?_
  refine SepWP.exists_elim fun z37 => ?_
  refine SepWP.exists_elim fun z36 => ?_
  refine SepWP.exists_elim fun z35 => ?_
  refine SepWP.exists_elim fun z34 => ?_
  refine SepWP.exists_elim fun z33 => ?_
  wp_sym_steps 20
  refine next _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,v0]
    clear next hcode hpc hrun hal x0 x1 x2 x3 x4 x22 x10 x23 x8 v0 v1 v3 v4 z33 z34 z35 z36 z37 z38 z39 z40 z51 z52
    try simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run,
      id_pure, id_bind, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    try lanes2
    try simp only [be32]
    bv_slice
  · refine ⟨fun j hj => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
  all_goals
    clear next hcode hal hpc hrun x0 x1 x2 x3 x4 x22 x10 x23 x8 v0 v1 v3 v4 z33 z34 z35 z36 z37 z38 z39 z40 z51 z52
    first | exact Vec.rb0 d.tree | exact Vec.rb1 d.tree | exact Vec.rb2 d.tree |
      exact Vec.rb3 d.tree | exact Vec.rb4 d.tree | exact Vec.rb5 d.tree |
      exact Vec.rb6 d.tree | exact Vec.rb7 d.tree | (try simp only [be32]); bv_slice

end Harness.Sha2.Fors32
