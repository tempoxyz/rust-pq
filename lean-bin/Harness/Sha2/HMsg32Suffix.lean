import Harness.Sha2.HMsg32Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem suffix (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (pm ptr : BitVec 64) (abc msg : List (BitVec 8)) (off : Nat)
    (ha : abc.length = 96) (hl : msg.length < 32) (hf : off+2048 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2244cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 msg.length)
    (x23 : s.readReg64 (.gpr 23#5) = pm)
    (x25 : s.readReg64 (.gpr 25#5) = 96#64)
    (x28 : s.readReg64 (.gpr 28#5) = ptr)
    (next : ∀ t : State, t.pc = 0x2244f8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →

      KeepRegsV [19#5, 20#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      ((ptr ↦ₛ (abc ++ msg)) ∗
       (pm ↦ₛ msg) ∗
       ((s.sp + 48#64) ↦ₛ Spec.sha512 (abc ++ msg)) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       SF.HeapPost off ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((ptr ↦ₛ abc) ∗
       memRegion (ptr + 96#64) msg.length ∗
       (pm ↦ₛ msg) ∗
       memRegion (s.sp + 48#64) 64 ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       HeapAt off ∗ F) post := by
  have hcode := hMsg32_hasCode
  wp_sym_steps 4
  refine Mgf.pf (Mgf.f2 (by sep_focus)) (SF.call_memcpy_n hmc _ (ptr + 96#64) pm msg msg.length rfl (by omega)
    _ 0x2244dc#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua xus cu _
  have us : u.sp = s.sp := by simp only [wp_norm, xus]
  have u22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 msg.length := by simp only [wp_norm, cu.2.2.2.1, x22]
  have u28 : u.readReg64 (.gpr 28#5) = ptr := by simp only [wp_norm, cu.2.2.2.2.2.2.2.2.2.1, x28]
  have u25 : u.readReg64 (.gpr 25#5) = 96#64 := by simp only [wp_norm, cu.2.2.2.2.2.2.1, x25]
  wp_sym_steps 7
  refine Harness.Sha2.Sched.pre_eq ?_ (Mgf.call_sf_with true (Buf.iv512 hms hmc) _ (s.sp + 48#64) 0x2002b0#64 Spec.SHA512.H0 0 ptr (abc ++ msg) off rfl
    (by rw [List.length_append]; omega) hf
    ((pm ↦ₛ msg) ∗
     F) 0x2244f8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [pointsToBytes_append,ha];simp only [State.sp_setPC, State.sp_writeReg64, reduceCtorEq, ite_false,us];try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *; simpa [wp_norm] using ua
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · rw [List.length_append,ha,BitVec.ofNat_add];simp [wp_norm]
  intro t tp tr ta xts ct
  have ts : t.sp = s.sp := by simp only [wp_norm, xts, us]
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ?_)
  · rw [SF.sha512_eq]
    simp only [State.sp_setPC, State.sp_writeReg64, reduceCtorEq, ite_false,us]; try ac_rfl
  · refine ⟨fun r h => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl
      · simp only [wp_norm, ct.1, cu.1]
      · simp only [wp_norm, ct.2.1, cu.2.1]
      · simp only [wp_norm, ct.2.2.2.2.2.1, cu.2.2.2.2.2.1]
    · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.2.2.2, cu.2.2.2.2.2.2.2.2.2.2.2]

end Harness.Sha2.HMsg32
