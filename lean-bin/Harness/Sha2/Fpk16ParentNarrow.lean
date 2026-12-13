import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentLoad
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude


namespace Path

set_option maxHeartbeats 32000000 in
theorem narrowTree (s : State) (d : Args) (z416 z424 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216d04#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = BitVec.setWidth 64 (be32 d.kp))
    (x12 : s.readReg64 (.gpr 12#5) = d.ap)
    (x19 : s.readReg64 (.gpr 19#5) = 0#64)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a)
    (x21 : s.readReg64 (.gpr 21#5) = (s.sp + 2784#64))
    (x22 : s.readReg64 (.gpr 22#5) = 31#64)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (64*d.k))
    (x27 : s.readReg64 (.gpr 27#5) = (s.sp + 544#64))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (v0 : s.readVReg128 0#5 = ((rev64 d.tree >>> 40) ++ (rev64 d.tree >>> 32)))
    (v1 : s.readVReg128 1#5 = ((rev64 d.tree >>> 24) ++ (rev64 d.tree >>> 16)))
    (v2 : s.readVReg128 2#5 = ((rev64 d.tree >>> 8) ++ rev64 d.tree))
    (v3 : s.readVReg128 3#5 = ((rev64 d.tree >>> 56) ++ (rev64 d.tree >>> 48)))
    (v5 : s.readVReg128 5#5 = 0xffffffe8fffffff0#64 ++ 0xfffffff800000000#64)
    (next : ∀ t : State, t.pc = 0x216d34#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Header t d 0 → BitVec.truncate 64 (t.readVReg128 8#5) = rev64 d.tree → (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      t.readVReg128 1#5 = 0#64 ++ (((be32 d.kp).extractLsb' 24 16) ++ ((be32 d.kp).extractLsb' 16 16) ++ ((be32 d.kp).extractLsb' 8 16) ++ ((be32 d.kp).extractLsb' 0 16)) →
      SepWP Harness.Text.textProg target t
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 416#64) ↦₃₂ d.typ) ∗
       ((s.sp + 424#64) ↦₃₂ d.layer) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 416#64) ↦₃₂ z416) ∗
       ((s.sp + 424#64) ↦₃₂ z424) ∗ F) post := by
  have hcode := fpk16_hasCode
  wp_sym_steps 12
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl | (try simp [x20]) <;> try bv_omega
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false]
    try simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, Id.run,id_pure,id_bind,
      Nat.reduceMul,Nat.reduceSub,Nat.reduceAdd]
    try simp only [List.foldl_cons,List.foldl_nil,List.range_succ,List.range_zero,List.nil_append,List.cons_append,Nat.reduceMul]
    clear hpc hrun hal hcode next x8 x12 x19 x20 x21 x22 x25 x27 x28 x29 v0 v1 v2 v3 v5
    try lanes
    all_goals try bv_slice
  · rfl
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false]
    try simp only [List.foldl_cons,List.foldl_nil,List.range_succ,List.range_zero,List.nil_append,List.cons_append,Nat.reduceMul]
    clear hpc hrun hal hcode next x8 x12 x19 x20 x21 x22 x25 x27 x28 x29 v0 v1 v2 v3 v5
    bv_slice

end Path

end Harness.Sha2.Fpk16
