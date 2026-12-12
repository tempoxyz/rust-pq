import Harness.Sha2.Xpk16Code
import Harness.Sha2.Xpk16Math
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Sha2.Xpk16Shift
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.ThashVals16
arm64_proof_prelude

private theorem shr (len : Nat) (h : len < 2^32) :
    BitVec.ofNat 64 len >>> 4 = BitVec.ofNat 64 (len / 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem narrow (s : State) (sigp : BitVec 64) (len : Nat)
    (tree : BitVec 64) (kp : BitVec 32) (hL : len < 2^32)
    (z16 z24 z56 z152 : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218da4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = BitVec.setWidth 64 (be32 kp))
    (x9 : s.readReg64 (.gpr 9#5) = 0x200000#64)
    (x19 : s.readReg64 (.gpr 19#5) = tree)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (kp))
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (x26 : s.readReg64 (.gpr 26#5) = sigp)
    (v0 : s.readVReg128 0#5 = ((rev64 tree >>> 40) ++ (rev64 tree >>> 32)))
    (v1 : s.readVReg128 1#5 = ((rev64 tree >>> 24) ++ (rev64 tree >>> 16)))
    (v2 : s.readVReg128 2#5 = ((rev64 tree >>> 8) ++ rev64 tree))
    (v3 : s.readVReg128 3#5 = ((rev64 tree >>> 56) ++ (rev64 tree >>> 48)))
    (next : ∀ t : State, t.pc = 0x218de0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 (.gpr 20#5) = 0#64 →
      t.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (kp) →
      t.readReg64 (.gpr 24#5) = 18446744073709549376#64 →
      t.readReg64 (.gpr 26#5) = sigp →
      t.readVReg128 0#5 = 0#64 ++ rev64 tree →
      t.readVReg128 1#5 = 0#64 ++ (((be32 kp).extractLsb' 24 16) ++ ((be32 kp).extractLsb' 16 16) ++ ((be32 kp).extractLsb' 8 16) ++ ((be32 kp).extractLsb' 0 16)) →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 24#64) ↦₆₄ sigp) ∗
       ((s.sp + 56#64) ↦₆₄ tree) ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 (len / 16)) ∗
       Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ z16) ∗
       ((s.sp + 24#64) ↦₆₄ z24) ∗
       ((s.sp + 56#64) ↦₆₄ z56) ∗
       ((s.sp + 152#64) ↦₆₄ z152) ∗
       Tables ∗ F) post := by
  have hcode := xpk16_hasCode
  simp only [Tables] at next ⊢
  wp_sym_steps 15
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [shr len hL]
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm] <;> exact x22
  · simp [wp_norm]
  · simp [wp_norm] <;> exact x26
  all_goals
    simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false]
    try simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, Id.run,id_pure,id_bind,
      Nat.reduceMul,Nat.reduceSub,Nat.reduceAdd]
    try simp only [List.foldl_cons,List.foldl_nil,List.range_succ,List.range_zero,List.nil_append,List.cons_append,
      Nat.reduceMul]
    clear hpc hrun hal hcode next x8 x9 x19 x22 x21 x26 v0 v1 v2 v3
    bv_slice

end Harness.Sha2.Xpk16
