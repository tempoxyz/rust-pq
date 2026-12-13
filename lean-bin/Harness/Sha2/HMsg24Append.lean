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
theorem fromShort (s : State)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21d828#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x24 : s.readReg64 (.gpr 24#5) = 48#64)
    (next : ∀ t : State, t.pc = 0x21d838#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →

      KeepRegsV [19#5, 20#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ 48#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ 48#64) ∗ F) post := by
  have hcode := hMsg24_hasCode
  wp_sym_steps 4
  refine next _ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨fun r h => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxHeartbeats 12000000 in
theorem fromLong (s : State)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21d708#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x24 : s.readReg64 (.gpr 24#5) = 48#64)
    (next : ∀ t : State, t.pc = 0x21d838#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →

      KeepRegsV [19#5, 20#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ 48#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ 48#64) ∗ F) post := by
  have hcode := hMsg24_hasCode
  wp_sym_steps 4
  refine next _ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨fun r h => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxHeartbeats 12000000 in
theorem appendHash (s : State) (hmc : MemcpyOk) (bp : BitVec 64) (rs hash : List (BitVec 8)) (hi : Nat)
    (hrs : rs.length = 48) (hh : hash.length = 64) (hf : hi+112 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21d838#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x24 : s.readReg64 (.gpr 24#5) = 48#64)
    (next : ∀ t : State, t.pc = 0x21d728#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 21#5) = (newPtr1 hi) →
      t.readReg64 (.gpr 24#5) = 48#64 →
      KeepRegsV [19#5, 20#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ 112#64) ∗
       ((s.sp + 32#64) ↦₆₄ (newPtr1 hi)) ∗
       ((s.sp + 40#64) ↦₆₄ 48#64) ∗
       (bp ↦ₛ rs) ∗
       ((s.sp + 48#64) ↦ₛ hash) ∗
       ((newPtr1 hi) ↦ₛ (rs ++ hash)) ∗
       HeapAt (hi+112) ∗
       stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ 48#64) ∗
       ((s.sp + 32#64) ↦₆₄ bp) ∗
       ((s.sp + 40#64) ↦₆₄ 48#64) ∗
       (bp ↦ₛ rs) ∗
       ((s.sp + 48#64) ↦ₛ hash) ∗
       HeapAt hi ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := hMsg24_hasCode
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (Buf.extend hmc _ (s.sp + 24#64) bp rs 48 64 hi hrs (by decide) (by decide) hf
    (((s.sp + 40#64) ↦₆₄ 48#64) ∗
     ((s.sp + 48#64) ↦ₛ hash) ∗
     F) 0x21d850#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua xus cu
  have us : u.sp = s.sp := by simp only [wp_norm, xus]
  simp only [State.sp_setPC, State.sp_writeReg64,
    reduceCtorEq, ite_false, BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 6
  refine Mgf.pf (Mgf.f2 (by sep_focus)) (SF.call_memcpy_n hmc _ ((newPtr1 hi) + 48#64) (s.sp + 48#64) hash 64 hh (by omega)
    _ 0x21d728#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *; simpa [wp_norm] using ua
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta xts ct _
  have ts : t.sp = s.sp := by simp only [wp_norm, xts, us]
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ?_ ?_ ?_)
  · rw [pointsToBytes_append, hrs]
    simp only [Nat.reduceAdd,BitVec.add_assoc, stackFrameAt_eq_memRegion _ 112];try frame_perm
  · simp only [wp_norm, ct.2.2.1]
  · simp only [wp_norm, ct.2.2.2.2.2.1]
  · refine ⟨fun r h => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · simp only [wp_norm, ct.1, cu.1]
      · simp only [wp_norm, ct.2.1, cu.2.1]
    · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.2.2.2, cu.2.2.2.2.2.2.2.2.2.2.2]

end Harness.Sha2.HMsg24
