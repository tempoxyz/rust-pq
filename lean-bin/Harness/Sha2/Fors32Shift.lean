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

set_option maxRecDepth 32000 in
set_option maxHeartbeats 15000000 in
theorem shift (s : State) (d : Info) (out : BitVec 64) (h i : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224bcc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 160#64))
    (x1 : s.readReg64 (.gpr 1#5) = d.seed)
    (x2 : s.readReg64 (.gpr 2#5) = (s.sp + 32#64))
    (x3 : s.readReg64 (.gpr 3#5) = 128#64)
    (x4 : s.readReg64 (.gpr 4#5) = 0#64)
    (x22 : s.readReg64 (.gpr 22#5) = out)
    (x10 : s.readReg64 (.gpr 10#5) = (s.sp + 33#64))
    (x23 : s.readReg64 (.gpr 23#5) = (s.sp + 32#64))
    (v0 : s.readVReg128 0#5 = be32 d.kp ++ be32 d.kp ++ be32 d.kp ++ 3#32)
    (v1 : s.readVReg128 1#5 = be32 h ++ be32 h ++ be32 h ++ be32 d.kp)
    (v2 : s.readVReg128 2#5 = 0#64 ++ rev64 d.tree)
    (v3 : s.readVReg128 3#5 = 0xfffffff0fffffff8#64 ++ 0x00000000ffffffe8#64)
    (v4 : s.readVReg128 4#5 = 0#64 ++ ((be32 i >>> 24)).extractLsb' 0 16 ++ ((be32 i >>> 16)).extractLsb' 0 16 ++ ((be32 i >>> 8)).extractLsb' 0 16 ++ (be32 i).extractLsb' 0 16)
    (v5 : s.readVReg128 5#5 = 0xfffffff0fffffff8#64 ++ 0#64)
    (next : ∀ t : State, t.pc = 0x224be0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 0#5) = (s.sp + 160#64) →
      t.readReg64 (.gpr 1#5) = d.seed →
      t.readReg64 (.gpr 2#5) = (s.sp + 32#64) →
      t.readReg64 (.gpr 3#5) = 128#64 →
      t.readReg64 (.gpr 4#5) = 0#64 →
      t.readReg64 (.gpr 22#5) = out →
      t.readReg64 (.gpr 10#5) = (s.sp + 33#64) →
      t.readReg64 (.gpr 23#5) = (s.sp + 32#64) →
      t.readReg64 (.gpr 8#5) = rev64 d.tree →
      t.readVReg128 0#5 = (be32 d.kp >>> 16) ++ (be32 d.kp >>> 8) ++ be32 d.kp ++ 3#32 →
      t.readVReg128 1#5 = (be32 h >>> 16) ++ (be32 h >>> 8) ++ be32 h ++ (be32 d.kp >>> 24) →
      t.readVReg128 3#5 = BitVec.setWidth 128 ((be32 i).extractLsb' 16 16) →
      t.readVReg128 4#5 = BitVec.setWidth 128 ((be32 i).extractLsb' 8 16) →
      KeepRegs [27#5, 28#5] s t → SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := fors32_hasCode
  wp_sym_steps 5
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · simp [wp_norm]
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false,v0]
    clear hcode hpc hrun hal next x0 x1 x2 x3 x4 x22 x10 x23 v0 v1 v2 v3 v4 v5
    try simp only [Int.reduceToNat]
    try lanes2
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false,v1]
    clear hcode hpc hrun hal next x0 x1 x2 x3 x4 x22 x10 x23 v0 v1 v2 v3 v4 v5
    try simp only [Int.reduceToNat]
    try lanes2
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false,v3]
    clear hcode hpc hrun hal next x0 x1 x2 x3 x4 x22 x10 x23 v0 v1 v2 v3 v4 v5
    simp (config := {decide := true}) only [evalSimdDupScalar,getSimdLane,ite_true,ite_false,
      BitVec.toNat_ofNat,Nat.reduceMod,Nat.reducePow,Nat.reduceShiftRight,Nat.reduceMul,
      show 1#128 <<< (16 : Nat) - 1#128 = 65535#128 from rfl]
    generalize be32 i = w
    bv_slice
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,ite_true,ite_false,v4]
    clear hcode hpc hrun hal next x0 x1 x2 x3 x4 x22 x10 x23 v0 v1 v2 v3 v4 v5
    simp (config := {decide := true}) only [evalSimdDupScalar,getSimdLane,ite_true,ite_false,
      BitVec.toNat_ofNat,Nat.reduceMod,Nat.reducePow,Nat.reduceShiftRight,Nat.reduceMul,
      show 1#128 <<< (16 : Nat) - 1#128 = 65535#128 from rfl]
    generalize be32 i = w
    bv_slice
  · refine ⟨fun j hj => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Fors32
