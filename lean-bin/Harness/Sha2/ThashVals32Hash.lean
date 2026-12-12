import Harness.Sha2.ThashVals32Blocks
import Harness.Sha2.ThashVals32Pad
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.ThashVals32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.C512
arm64_proof_prelude

set_option hygiene false in
local macro "link_step" n:num : tactic => `(tactic| (
  intro s F tg post pc run al next
  have hcode := tv_hasCode
  wp_sym_steps $n
  apply next
  all_goals try (simp [wp_norm,run]; done)
  · unfold State.spAligned at *;simpa [wp_norm] using al
  · exact ⟨by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm],by simp [wp_norm],by simp [wp_norm]⟩))

theorem copy0 : CopyAt 0x227c98#64 0x227ca8#64 := by link_step 4
theorem step1 : Batch 1 2 0x227ca8#64 0x227cd0#64 :=
  block (m := 0x227cc0#64) (by decide) (by link_step 6) (by link_step 4)
theorem step2 : Batch 2 3 0x227cd0#64 0x227cf8#64 :=
  block (m := 0x227ce8#64) (by decide) (by link_step 6) (by link_step 4)
theorem step3 : Batch 3 4 0x227cf8#64 0x227d20#64 :=
  block (m := 0x227d10#64) (by decide) (by link_step 6) (by link_step 4)
theorem step4 : Batch 4 5 0x227d20#64 0x227d48#64 :=
  block (m := 0x227d38#64) (by decide) (by link_step 6) (by link_step 4)
theorem step5 : Batch 5 6 0x227d48#64 0x227d70#64 :=
  block (m := 0x227d60#64) (by decide) (by link_step 6) (by link_step 4)
theorem step6 : Batch 6 7 0x227d70#64 0x227d98#64 :=
  block (m := 0x227d88#64) (by decide) (by link_step 6) (by link_step 4)
theorem step7 : Batch 7 8 0x227d98#64 0x227dc0#64 :=
  block (m := 0x227db0#64) (by decide) (by link_step 6) (by link_step 4)
theorem step8 : Batch 8 9 0x227dc0#64 0x227de8#64 :=
  block (m := 0x227dd8#64) (by decide) (by link_step 6) (by link_step 4)
theorem step9 : Batch 9 10 0x227de8#64 0x227e10#64 :=
  block (m := 0x227e00#64) (by decide) (by link_step 6) (by link_step 4)
theorem step10 : Batch 10 11 0x227e10#64 0x227e38#64 :=
  block (m := 0x227e28#64) (by decide) (by link_step 6) (by link_step 4)
theorem step11 : Batch 11 12 0x227e38#64 0x227e60#64 :=
  block (m := 0x227e50#64) (by decide) (by link_step 6) (by link_step 4)
theorem step12 : Batch 12 13 0x227e60#64 0x227e88#64 :=
  block (m := 0x227e78#64) (by decide) (by link_step 6) (by link_step 4)
theorem step13 : Batch 13 14 0x227e88#64 0x227eb0#64 :=
  block (m := 0x227ea0#64) (by decide) (by link_step 6) (by link_step 4)
theorem step14 : Batch 14 15 0x227eb0#64 0x227ed8#64 :=
  block (m := 0x227ec8#64) (by decide) (by link_step 6) (by link_step 4)
theorem step15 : Batch 15 16 0x227ed8#64 0x227f00#64 :=
  block (m := 0x227ef0#64) (by decide) (by link_step 6) (by link_step 4)
theorem step16 : Batch 16 17 0x227f00#64 0x227f28#64 :=
  block (m := 0x227f18#64) (by decide) (by link_step 6) (by link_step 4)
theorem step17 : Batch 17 18 0x227f28#64 0x227f50#64 :=
  block (m := 0x227f40#64) (by decide) (by link_step 6) (by link_step 4)

theorem remaining : Batch 1 18 0x227ca8#64 0x227f50#64 :=
  step1.append (step2.append (step3.append (step4.append (step5.append (step6.append (step7.append (step8.append (step9.append (step10.append (step11.append (step12.append (step13.append (step14.append (step15.append (step16.append (step17))))))))))))))))

theorem hash (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (seed : BitVec 64)
    (st : List (BitVec 64)) (ac bs : List (BitVec 8)) (hs : st.length = 8)
    (hac : ac.length = 22) (hb : bs.length = 4288)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x227c70#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (h20 : s.readReg64 (.gpr 20#5) = seed)
    (next : ∀ sf : State, sf.pc = 0x227f50#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp → KeepRegs [19#5, 24#5, 25#5, 26#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 2336#64) ↦ₛ enc64 (SF.foldB st (workspace ac bs) 18)) ∗
         (seed ↦ₛ enc64 st) ∗ memRegion (s.sp + 2400#64) 64 ∗ memRegion (s.sp + 32#64) 2304 ∗
         (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦ₛ (ac ++ vpre bs 67)) ∗ ((s.sp + 2198#64) ↦ₛ List.replicate 138 0#8) ∗
       (seed ↦ₛ enc64 st) ∗ memRegion (s.sp + 2336#64) 64 ∗ memRegion (s.sp + 2400#64) 64 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗ F) post := by
  have hd := ws_length ac bs hac hb
  let data := workspace ac bs
  have hi : SF.foldB st data 0 = st := by simp only [SF.foldB,List.range_zero,List.foldl_nil]
  refine pad s seed ac bs hac hb _ _ _ hpc hrun hal h20 ?_
  intro u pu ru au su lr d x a l i ku
  refine Harness.Sha2.Sched.pre_eq ?_ (compressOne hms hmc u seed 0x227c98#64 st data 0 hs hd
    (by decide) (memRegion (s.sp + 2336#64) 64 ∗ F) _ _ pu ru au lr (by rw [su];exact d)
    x (by rw [su];exact a) l i ?_)
  · rw [su,hi]; unfold data; frame_perm
  intro v p r al' sv kv
  refine Harness.Sha2.Sched.pre_eq ?_ (transfer hmc copy0 v (enc64 (SF.foldB st data 1))
    (by rw [enc64_length,SF.foldB_length _ _ hs])
    ((seed ↦ₛ enc64 st) ∗ ((s.sp + 32#64) ↦ₛ data) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗ F) _ _ p r al' ?_)
  · rw [su,sv,su,hi]; frame_perm
  intro u1 pu1 ru1 au1 su1 ku1
  have s1 := su1.trans (sv.trans su)
  refine Harness.Sha2.Sched.pre_eq ?_ (remaining hms hmc u1 st data
    ((seed ↦ₛ enc64 st) ∗ F) _ _ hs hd pu1 ru1 au1 ?_)
  · rw [s1,sv,su]; frame_perm
  intro sf pf rf af sp kf
  refine SepWP.weaken_pre ?_ (next sf pf rf af (sp.trans s1) (((ku.trans kv).trans ku1).trans kf))
  rw [s1]
  sep_frame_apply Harness.Alloc.entails_frame_left
    (pointsToBytes_entails_memRegion_of_length (a := s.sp + 32#64) (show data.length = 2304 from hd))
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.ThashVals32
