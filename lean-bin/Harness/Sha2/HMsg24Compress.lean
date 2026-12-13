import Harness.Sha2.HMsg24Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg24
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem compress (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (blk : List (BitVec 8)) (hb : blk.length = 128)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21d6d4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x21d6f0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →

      KeepRegsV [19#5, 20#5, 22#5, 23#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 240#64) ↦ₛ C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 blk)) ∗
       ((s.sp + 112#64) ↦ₛ blk) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 240#64) 64 ∗
       ((s.sp + 112#64) ↦ₛ blk) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1376 ∗ F) post := by
  have hcode := hMsg24_hasCode
  wp_sym_steps 7
  refine Harness.Sha2.Sched.pre_eq ?_ (SF.call_c512_with true (C512.c512With_ok true hms hmc) _ (s.sp + 240#64) 0x2002b0#64 (s.sp + 112#64) Spec.SHA512.H0 blk 0
    (by omega) (by omega) rfl
    (F) 0x21d6f0#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [State.sp_setPC, State.sp_writeReg64,reduceCtorEq, ite_false];frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · rw [hb]; simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta xts ct
  have ts : t.sp = s.sp := by simp only [wp_norm, xts]
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ?_)
  · rw [List.drop_zero,List.take_of_length_le (by omega)]
    simp only [State.sp_setPC, State.sp_writeReg64, reduceCtorEq, ite_false];frame_perm
  · refine ⟨fun r h => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · simp only [wp_norm, ct.1]
      · simp only [wp_norm, ct.2.1]
      · simp only [wp_norm, ct.2.2.2.1]
      · simp only [wp_norm, ct.2.2.2.2.1]
      · simp only [wp_norm, ct.2.2.2.2.2.1]
    · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.2.2.2]

end Harness.Sha2.HMsg24
