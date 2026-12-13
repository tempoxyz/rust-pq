import Harness.Sha2.PrfMsg32Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg32Math
import Harness.Sha2.PrfWide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem finalBlock (s : State) (d : List (BitVec 8)) (h : d.length = 64) :
    ((s.sp + 480#64) ↦ₛ (lastBlock d)) =
      ((s.sp + 480#64) ↦ₛ d) ∗
       ((s.sp + 544#64) ↦₈ 128#8) ∗
       ((s.sp + 545#64) ↦ₛ List.replicate 61 0#8) ∗
       ((s.sp + 606#64) ↦₈ 6#8) ∗
       ((s.sp + 607#64) ↦₈ 0#8) := by
  unfold lastBlock
  simp only [pointsToBytes_append,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,
    List.length_append,List.length_replicate,List.length_cons,List.length_nil,Nat.reduceAdd,h,
    BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]

theorem zeroTail (s : State) :
    ((s.sp + 545#64) ↦ₛ List.replicate 63 0#8) =
      ((s.sp + 545#64) ↦ₛ List.replicate 61 0#8) ∗
       ((s.sp + 606#64) ↦₈ 0#8) ∗
       ((s.sp + 607#64) ↦₈ 0#8) := by
  rw [show List.replicate 63 0#8 = List.replicate 61 0#8 ++ [0#8,0#8] by rfl]
  simp only [pointsToBytes_append,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,
    List.length_replicate,BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]

set_option maxHeartbeats 16000000 in
theorem finalize (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (key input : List (BitVec 8))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224010#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = (s.sp + 480#64))
    (x23 : s.readReg64 (.gpr 23#5) = 128#64)
    (next : ∀ t : State, t.pc = 0x224044#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 24#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 416#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)))) ∗
       ((s.sp + 480#64) ↦ₛ (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input))) ∗
       ((s.sp + 608#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)) (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input))))) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 416#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)))) ∗
       ((s.sp + 480#64) ↦ₛ (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input)) ∗
       memRegion (s.sp + 544#64) 64 ∗
       memRegion (s.sp + 608#64) 64 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗ F) post := by
  have hcode := prfMsg32_hasCode
  rw [memRegion_split' (b := (s.sp + 544#64)) (N := 64) (n := 1) (k := 63)
      (b' := (s.sp + 545#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),memRegion_one]
  simp only [sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun v => ?_
  wp_sym_steps 4
  refine Mgf.pf (by sep_focus) (call_memset hms _ (s.sp + 545#64) 0#8 63 (by decide) _ 0x224020#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua xus cu _
  have us : u.sp = s.sp := by simp only [wp_norm,xus]
  have u23 : u.readReg64 (.gpr 23#5) = 128#64 := by simp only [wp_norm,cu.2.2.2.2.1,x23]
  rw [zeroTail]
  simp only [sepConj_assoc]
  wp_sym_steps 9
  refine Harness.Sha2.Sched.pre_eq ?_ (PrfWide.block hms hmc false _ (s.sp + 608#64) (s.sp + 416#64) (s.sp + 480#64) (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)) (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input)) (SF.compress_length _ _) (last_len _ (inner_len _ _))
    F 0x224044#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [finalBlock _ _ (inner_len _ _)];simp only [State.sp_setPC,State.sp_writeReg64,State.sp_setMem,State.sp_setPState,reduceCtorEq,ite_false, us, C512.stateMem, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd];frame_perm
  · simp [wp_norm]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *; simpa [wp_norm] using ua
  · simp [wp_norm]
  · simp [wp_norm,us]
  · simp [wp_norm,us]
  · simp [wp_norm,us]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta xts ct
  have ts : t.sp = s.sp := by simp only [wp_norm,xts, us]
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ?_)
  · simp only [State.sp_setPC,State.sp_writeReg64,State.sp_setMem,State.sp_setPState,reduceCtorEq,ite_false, us, C512.stateMem, ↓reduceIte];frame_perm
  · refine ⟨fun r h => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [wp_norm, ct.1, cu.1]
      · simp only [wp_norm, ct.2.2.2.2.2.1, cu.2.2.2.2.2.1]
      · simp only [wp_norm, ct.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.1]
      · simp only [wp_norm, ct.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.1]
      · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.1]
      · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.2.1]
    · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.2.2.2, cu.2.2.2.2.2.2.2.2.2.2.2]

end Harness.Sha2.PrfMsg32
