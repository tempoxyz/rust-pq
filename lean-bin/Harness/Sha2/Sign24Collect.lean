import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Table
import Harness.Sha2.Kg24Specs
import Harness.Sha2.ThashVals16NeonA
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24 Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 28000000 in
theorem collect (s : State) (tree : BitVec 64) (kp : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21c604#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (v0 : s.readVReg128 0#5 = 0xffffffffffffffff#64 ++ 0x3830282018100800#64)
    (v2 : s.readVReg128 2#5 = ((rev64 tree) >>> 8) ++ ((rev64 tree) >>> 0))
    (v3 : s.readVReg128 3#5 = ((rev64 tree) >>> 24) ++ ((rev64 tree) >>> 16))
    (v4 : s.readVReg128 4#5 = ((rev64 tree) >>> 40) ++ ((rev64 tree) >>> 32))
    (v5 : s.readVReg128 5#5 = ((rev64 tree) >>> 56) ++ ((rev64 tree) >>> 48))
    (v1 : s.readVReg128 1#5 = 0#64 ++ (BitVec.truncate 16 (be32 kp >>> 24)) ++ (BitVec.truncate 16 (be32 kp >>> 16)) ++ (BitVec.truncate 16 (be32 kp >>> 8)) ++ (BitVec.truncate 16 (be32 kp >>> 0)))
    (next : ∀ (t : State) (q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 64), t.pc = 0x21c620#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 28#5) = rev64 tree →
      BitVec.setWidth 8 q6 = kp.extractLsb' 24 8 →
      BitVec.setWidth 8 q0 = kp.extractLsb' 16 8 →
      BitVec.setWidth 8 q2 = kp.extractLsb' 8 8 →
      BitVec.setWidth 8 q4 = kp.extractLsb' 0 8 →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 272#64) ↦₆₄ q0) ∗
       ((s.sp + 280#64) ↦₆₄ q1) ∗
       ((s.sp + 288#64) ↦₆₄ q2) ∗
       ((s.sp + 296#64) ↦₆₄ q3) ∗
       ((s.sp + 304#64) ↦₆₄ q4) ∗
       ((s.sp + 312#64) ↦₆₄ q5) ∗
       ((s.sp + 320#64) ↦₆₄ q6) ∗
       ((s.sp + 328#64) ↦₆₄ q7) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 288#64) 8 ∗
       memRegion (s.sp + 296#64) 8 ∗
       memRegion (s.sp + 304#64) 8 ∗
       memRegion (s.sp + 312#64) 8 ∗
       memRegion (s.sp + 320#64) 8 ∗
       memRegion (s.sp + 328#64) 8 ∗ F) post := by
  have hcode := sign24_hasCode
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z328 => ?_
  refine SepWP.exists_elim fun z320 => ?_
  refine SepWP.exists_elim fun z312 => ?_
  refine SepWP.exists_elim fun z304 => ?_
  refine SepWP.exists_elim fun z296 => ?_
  refine SepWP.exists_elim fun z288 => ?_
  refine SepWP.exists_elim fun z280 => ?_
  refine SepWP.exists_elim fun z272 => ?_
  refine gather s (rev64 tree) _ target post hpc hrun hal v0 v2 v3 v4 v5 ?_
  wp_sym_steps 6
  refine next _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> first | rfl | bv_slice
  rotate_left 4
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
  all_goals
    clear hpc hrun hal hcode next v0 v1 v2 v3 v4 v5
    try simp (config := {decide := true}) only [evalSimdDupScalar,getSimdLane,BitVec.toNat_ofNat,
      Nat.reduceMod,Nat.reduceShiftRight,Nat.reduceMul,ite_true,ite_false]
    try simp only [be32]
    try rw [show ((1#128 <<< 16) - 1#128) = 65535#128 from rfl]
    bv_slice

end Harness.Sha2.Sign24
