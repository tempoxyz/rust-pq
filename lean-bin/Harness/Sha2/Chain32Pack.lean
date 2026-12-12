import Harness.Sha2.Chain32Sched
import Harness.Sha2.Chain16P1
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain32

arm64_proof_prelude

open Harness.Sha2.Chain16 in
theorem slice (t0 t1 t2 t3 : BitVec 8) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (t0 ++ t1 ++ t2 ++ t3) >>> 16 &&& 255#64) =
      BitVec.setWidth 32 t1 := by bv_lanes

theorem highByte (t0 t1 t2 t3 : BitVec 8) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 ((t0 ++ t1 ++ t2 ++ t3) >>> 16) &&& 280375465148160#64)) =
      BitVec.setWidth 64 (0#16 ++ t0 ++ 0#8) := by bv_lanes

theorem mask (t0 t1 t2 t3 : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 ((t0 ++ t1 ++ t2 ++ t3) >>> 16) &&& 65280#64) = (0#16 ++ t0 ++ 0#8) := by bv_lanes

set_option maxHeartbeats 16000000 in
open Harness.Sha2.Chain16 in
theorem pack (s : State) (c16 c17 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43 c44 c45 c46 c47 c48 c49 c50 c51 c52 c53 c54 c55 t0 t1 t2 t3 : BitVec 8)
    (h16 : BitVec 16) (a112 a120 u432 u440 u488 : BitVec 64)
    (u448 u452 u456 u460 u464 u468 u472 u476 u480 u484 u104 u140 u148 u152 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x226e08#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (t0 ++ t1 ++ t2 ++ t3))
    (h22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 ((t0 ++ t1 ++ t2 ++ t3) >>> 16))
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (h16 ++ c23 ++ c22))
    (h19 : s.readReg64 (.gpr 19#5) = BitVec.setWidth 64 (c27 ++ c26 ++ c25 ++ c24))
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (c31 ++ c30 ++ c29 ++ c28))
    (h26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (c35 ++ c34 ++ c33 ++ c32))
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (c39 ++ c38 ++ c37 ++ c36))
    (h20 : s.readReg64 (.gpr 20#5) = BitVec.setWidth 64 (c43 ++ c42 ++ c41 ++ c40))
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 (c55 ++ c54 ++ c53 ++ c52))
    (next : ∀ sf : State, sf.pc = 0x226e94#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp →
      sf.readReg64 (.gpr 8#5) = 0#64 →
      KeepRegsV [23#5, 24#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 108#64) ↦₃₂ (0#16 ++ c17 ++ c16)) ∗
       ((s.sp + 112#64) ↦₆₄ a112) ∗
       ((s.sp + 120#64) ↦₆₄ a120) ∗
       ((s.sp + 104#64) ↦₃₂ BitVec.setWidth 32 t1) ∗
       ((s.sp + 148#64) ↦₃₂ (t2 ++ t3 ++ c17 ++ c16)) ∗
       ((s.sp + 700#64) ↦₃₂ (t3 ++ t2 ++ t1 ++ t0)) ∗
       ((s.sp + 152#64) ↦₃₂ (c55 ++ c54 ++ c53 ++ c52)) ∗
       ((s.sp + 140#64) ↦₃₂ (0#16 ++ t0 ++ 0#8)) ∗
       ((s.sp + 696#64) ↦₃₂ (c47 ++ c46 ++ c45 ++ c44)) ∗
       ((s.sp + 156#64) ↦₃₂ (c51 ++ c50 ++ c49 ++ c48)) ∗
       ((s.sp + 432#64) ↦₆₄ a112) ∗
       ((s.sp + 440#64) ↦₆₄ a120) ∗
       ((s.sp + 448#64) ↦₃₂ (c16 ++ c17 ++ t3 ++ t2)) ∗
       ((s.sp + 452#64) ↦₃₂ (t1 ++ t0 ++ c22 ++ c23)) ∗
       ((s.sp + 456#64) ↦₃₂ (c24 ++ c25 ++ c26 ++ c27)) ∗
       ((s.sp + 460#64) ↦₃₂ (c28 ++ c29 ++ c30 ++ c31)) ∗
       ((s.sp + 464#64) ↦₃₂ (c32 ++ c33 ++ c34 ++ c35)) ∗
       ((s.sp + 468#64) ↦₃₂ (c36 ++ c37 ++ c38 ++ c39)) ∗
       ((s.sp + 472#64) ↦₃₂ (c40 ++ c41 ++ c42 ++ c43)) ∗
       ((s.sp + 476#64) ↦₃₂ (c44 ++ c45 ++ c46 ++ c47)) ∗
       ((s.sp + 480#64) ↦₃₂ (c48 ++ c49 ++ c50 ++ c51)) ∗
       ((s.sp + 484#64) ↦₃₂ (c52 ++ c53 ++ c54 ++ c55)) ∗
       ((s.sp + 488#64) ↦₆₄ BitVec.truncate 64 (s.readVReg128 8#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 108#64) ↦₃₂ (0#16 ++ c17 ++ c16)) ∗
       ((s.sp + 112#64) ↦₆₄ a112) ∗
       ((s.sp + 120#64) ↦₆₄ a120) ∗
       ((s.sp + 104#64) ↦₃₂ u104) ∗
       ((s.sp + 140#64) ↦₃₂ u140) ∗
       ((s.sp + 148#64) ↦₃₂ u148) ∗
       ((s.sp + 152#64) ↦₃₂ u152) ∗
       ((s.sp + 700#64) ↦₃₂ (t3 ++ t2 ++ t1 ++ t0)) ∗
       ((s.sp + 696#64) ↦₃₂ (c47 ++ c46 ++ c45 ++ c44)) ∗
       ((s.sp + 156#64) ↦₃₂ (c51 ++ c50 ++ c49 ++ c48)) ∗
       ((s.sp + 432#64) ↦₆₄ u432) ∗
       ((s.sp + 440#64) ↦₆₄ u440) ∗
       ((s.sp + 448#64) ↦₃₂ u448) ∗
       ((s.sp + 452#64) ↦₃₂ u452) ∗
       ((s.sp + 456#64) ↦₃₂ u456) ∗
       ((s.sp + 460#64) ↦₃₂ u460) ∗
       ((s.sp + 464#64) ↦₃₂ u464) ∗
       ((s.sp + 468#64) ↦₃₂ u468) ∗
       ((s.sp + 472#64) ↦₃₂ u472) ∗
       ((s.sp + 476#64) ↦₃₂ u476) ∗
       ((s.sp + 480#64) ↦₃₂ u480) ∗
       ((s.sp + 484#64) ↦₃₂ u484) ∗
       ((s.sp + 488#64) ↦₆₄ u488) ∗ F) post := by
  have hcode := chain_hasCode
  wp_sym_steps 35
  rw [p1_e1, p1_e2, p1_e7, rev4, rev4, rev4, rev4, rev4, rev4, rev4, rev4, slice, mask]
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ (by simp [wp_norm]) (by simp [wp_norm,hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) ?_)
  · frame_perm
  · refine ⟨fun i hi => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Chain32
