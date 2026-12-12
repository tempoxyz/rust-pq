import Harness.Sha2.ThashVals24Blocks
import Harness.Sha2.ThashVals24Pad
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.ThashVals24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.C512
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

theorem copy0 : CopyAt 0x220b60#64 0x220b70#64 := by link_step 4
theorem step1 : Batch 1 2 0x220b70#64 0x220b98#64 :=
  block (m := 0x220b88#64) (by decide) (by link_step 6) (by link_step 4)
theorem step2 : Batch 2 3 0x220b98#64 0x220bc0#64 :=
  block (m := 0x220bb0#64) (by decide) (by link_step 6) (by link_step 4)
theorem step3 : Batch 3 4 0x220bc0#64 0x220be8#64 :=
  block (m := 0x220bd8#64) (by decide) (by link_step 6) (by link_step 4)
theorem step4 : Batch 4 5 0x220be8#64 0x220c10#64 :=
  block (m := 0x220c00#64) (by decide) (by link_step 6) (by link_step 4)
theorem step5 : Batch 5 6 0x220c10#64 0x220c38#64 :=
  block (m := 0x220c28#64) (by decide) (by link_step 6) (by link_step 4)
theorem step6 : Batch 6 7 0x220c38#64 0x220c60#64 :=
  block (m := 0x220c50#64) (by decide) (by link_step 6) (by link_step 4)
theorem step7 : Batch 7 8 0x220c60#64 0x220c88#64 :=
  block (m := 0x220c78#64) (by decide) (by link_step 6) (by link_step 4)
theorem step8 : Batch 8 9 0x220c88#64 0x220cb0#64 :=
  block (m := 0x220ca0#64) (by decide) (by link_step 6) (by link_step 4)
theorem step9 : Batch 9 10 0x220cb0#64 0x220cd8#64 :=
  block (m := 0x220cc8#64) (by decide) (by link_step 6) (by link_step 4)

theorem remaining : Batch 1 10 0x220b70#64 0x220cd8#64 :=
  step1.append (step2.append (step3.append (step4.append (step5.append (step6.append (step7.append (step8.append (step9))))))))

theorem hash (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (seed : BitVec 64)
    (st : List (BitVec 64)) (ac bs : List (BitVec 8)) (hs : st.length = 8)
    (hac : ac.length = 22) (hb : bs.length = 3264)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x220b38#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (h20 : s.readReg64 (.gpr 20#5) = seed)
    (next : ∀ sf : State, sf.pc = 0x220cd8#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp → KeepRegs [19#5, 24#5, 25#5, 26#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 2320#64) ↦ₛ enc64 (SF.foldB st (workspace ac bs) 10)) ∗
         (seed ↦ₛ enc64 st) ∗ memRegion (s.sp + 2384#64) 64 ∗ memRegion (s.sp + 16#64) 2304 ∗
         (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦ₛ (ac ++ vpre bs 51)) ∗ ((s.sp + 1262#64) ↦ₛ List.replicate 1058 0#8) ∗
       (seed ↦ₛ enc64 st) ∗ memRegion (s.sp + 2320#64) 64 ∗ memRegion (s.sp + 2384#64) 64 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗ F) post := by
  have hd := ws_length ac bs hac hb
  let data := workspace ac bs
  have hi : SF.foldB st data 0 = st := by simp only [SF.foldB,List.range_zero,List.foldl_nil]
  refine pad s seed ac bs hac hb _ _ _ hpc hrun hal h20 ?_
  intro u pu ru au su lr d x a l i ku
  refine Harness.Sha2.Sched.pre_eq ?_ (compressOne hms hmc u seed 0x220b60#64 st data 0 hs hd
    (by decide) (memRegion (s.sp + 2320#64) 64 ∗ F) _ _ pu ru au lr (by rw [su];exact d)
    x (by rw [su];exact a) l i ?_)
  · rw [su,hi]; unfold data; frame_perm
  intro v p r al' sv kv
  refine Harness.Sha2.Sched.pre_eq ?_ (transfer hmc copy0 v (enc64 (SF.foldB st data 1))
    (by rw [enc64_length,SF.foldB_length _ _ hs])
    ((seed ↦ₛ enc64 st) ∗ ((s.sp + 16#64) ↦ₛ data) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗ F) _ _ p r al' ?_)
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
    (pointsToBytes_entails_memRegion_of_length (a := s.sp + 16#64) (show data.length = 2304 from hd))
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.ThashVals24
