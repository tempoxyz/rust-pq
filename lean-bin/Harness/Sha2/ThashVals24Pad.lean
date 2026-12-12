import Harness.Sha2.ThashVals24Code
import Harness.Sha2.ThashVals24Base
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.ThashVals24
open Harness.Sha2.Kg24 Harness.Adrs
arm64_proof_prelude

theorem splitZero (sp : BitVec 64) :
    ((sp + 1262#64) ↦ₛ List.replicate 1058 0#8) =
      ((sp + 1262#64) ↦₈ 0#8) ∗ ((sp + 1263#64) ↦ₛ List.replicate 31 0#8) ∗
      ((sp + 1294#64) ↦₁₆ 0#16) ∗ ((sp + 1296#64) ↦ₛ List.replicate 1024 0#8) := by
  have h : List.replicate 1058 (0#8) = [0#8] ++ List.replicate 31 0#8 ++ unpack16 0#16 ++
      List.replicate 1024 0#8 := by
    rw [show List.replicate 1058 (0#8) = List.replicate 34 0#8 ++ List.replicate 1024 0#8
      by rw [← List.replicate_add]]
    rfl
  rw [h,pointsToBytes_append,pointsToBytes_append,pointsToBytes_append,pointsTo16_eq_pointsToBytes]
  simp only [List.length_append, List.length_singleton, List.length_replicate,pointsToBytes_cons,
    pointsToBytes_nil,sepConj_emp,Nat.reduceAdd,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc,
    show (unpack16 0#16).length = 2 from rfl]

theorem buffer (sp : BitVec 64) (ac bs : List (BitVec 8)) (hac : ac.length = 22)
    (hb : bs.length = 3264) :
    ((sp + 16#64) ↦ₛ workspace ac bs) =
      ((sp + 16#64) ↦ₛ (ac ++ vpre bs 51)) ∗ ((sp + 1262#64) ↦₈ 0x80#8) ∗
      ((sp + 1263#64) ↦ₛ List.replicate 31 0#8) ∗ ((sp + 1294#64) ↦₁₆ 0xf02a#16) ∗
      ((sp + 1296#64) ↦ₛ List.replicate 1024 0#8) := by
  have hv := vpre_length bs hb 51 (Nat.le_refl _)
  rw [workspace,pointsToBytes_append,buf_length _ _ hac hb]
  rw [pointsTo16_eq_pointsToBytes, show unpack16 0xf02a#16 = [0x2a#8, 0xf0#8] from rfl]
  simp only [buf, pointsToBytes_append,List.length_append,hac,hv,List.length_singleton,
    List.length_replicate,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,Nat.reduceAdd,
    Nat.reduceMul,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]

theorem pad (s : State) (seed : BitVec 64) (ac bs : List (BitVec 8))
    (hac : ac.length = 22) (hb : bs.length = 3264)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x220b38#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hs : s.readReg64 (.gpr 20#5) = seed)
    (next : ∀ sf : State, sf.pc = 0x220dcc#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 .lr = 0x220b60#64 →
      sf.readReg64 (.gpr 0#5) = (s.sp + 2384#64) → sf.readReg64 (.gpr 1#5) = seed →
      sf.readReg64 (.gpr 2#5) = (s.sp + 16#64) → sf.readReg64 (.gpr 3#5) = 2304#64 →
      sf.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (128 * 0) →
      KeepRegs [19#5, 24#5, 25#5, 26#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf (((s.sp + 16#64) ↦ₛ workspace ac bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦ₛ (ac ++ vpre bs 51)) ∗ ((s.sp + 1262#64) ↦ₛ List.replicate 1058 0#8) ∗ F) post := by
  have hcode := tv_hasCode
  rw [splitZero]
  simp only [sepConj_assoc]
  wp_sym_steps 10
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [buffer _ _ _ hac hb]; frame_perm
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.ThashVals24
