import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16Counter
import Harness.Sha2.Grow
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem extendT (s : State) (hmc : MemcpyOk) (ptr : BitVec 64) (seed : List (BitVec 8)) (i off : Nat)
    (hi : i ≤ 1) (hf : off+64 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216420#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (32*i))
    (next : ∀ t : State, t.pc = 0x216440#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (32*i) →
      t.readReg64 (.gpr 24#5) = (newPtr1 off) →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 25#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 440#64) ↦₆₄ BitVec.ofNat 64 (32*(i+1))) ∗
       ((s.sp + 448#64) ↦₆₄ (newPtr1 off)) ∗
       ((s.sp + 456#64) ↦₆₄ BitVec.ofNat 64 (32*i)) ∗
       ((newPtr1 off) ↦ₛ stream seed (i+1)) ∗
       memRegion (s.sp + 176#64) 32 ∗
       HeapAt (off+32*(i+1)) ∗
       stackFrameAt s.sp 112 ∗
       anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 440#64) ↦₆₄ BitVec.ofNat 64 (32*i)) ∗
       ((s.sp + 448#64) ↦₆₄ ptr) ∗
       ((s.sp + 456#64) ↦₆₄ BitVec.ofNat 64 (32*i)) ∗
       (ptr ↦ₛ stream seed i) ∗
       ((s.sp + 176#64) ↦ₛ Spec.sha256 (seed ++ Spec.toByte i 4)) ∗
       HeapAt off ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := hMsg16_hasCode
  have nc : rnc1 (32*i) 32 (32*i) = 32*(i+1) := by
    unfold rnc1;split <;> split <;> omega
  wp_sym_steps 4
  rw [show BitVec.ofNat 64 (32*i) - BitVec.ofNat 64 (32*i) = 0#64 by bv_omega, ite_eq_left (by decide : (0#64).ule 31#64 = true)]
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (call_dr1 (dr1_ok hmc) _ (s.sp + 440#64) ptr (32*i) (32*i) 32 off (stream seed i) (stream_length _ _) (by omega) (by omega) (by omega) (by rw [nc];omega)
    (((s.sp + 456#64) ↦₆₄ BitVec.ofNat 64 (32*i)) ∗
     ((s.sp + 176#64) ↦ₛ Spec.sha256 (seed ++ Spec.toByte i 4)) ∗
     F) 0x216490#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
  simp only [nc, Nat.sub_self,memRegion_zero,emp_sepConj,
    show 32*(i+1)-32*i=32 by omega, State.sp_setPC, State.sp_writeReg64, State.sp_setPState, reduceCtorEq,
    ite_false,BitVec.add_assoc,BitVec.reduceAdd]
  wp_sym_steps 6
  refine Mgf.pf (Mgf.f2 (by sep_focus)) (SF.call_memcpy_n hmc _ (newPtr1 off + BitVec.ofNat 64 (32*i)) (s.sp + 176#64) (Spec.sha256 (seed ++ Spec.toByte i 4)) 32 (hashSize _) (by omega)
    _ 0x216440#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *; simpa [wp_norm] using ua
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta xts ct _
  have ts : t.sp = s.sp := by simp only [wp_norm, xts, us]

  refine SepWP.weaken_pre ?_ (next t tp tr ta ts ?_ ?_ ?_)
  · rw [stream_succ,pointsToBytes_append,stream_length]
    refine Mgf.ent1 (A := (ptr ↦ₛ stream seed i)) (by sep_focus) (entails_anyHeap _) ?_
    refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length
      (a := s.sp + 176#64) (hashSize (seed ++ Spec.toByte i 4))) ?_
    exact Entails.of_eq (by rw [stackFrameAt_eq_memRegion _ 112 (by decide)];frame_perm)
  · simp only [wp_norm, ct.2.2.2.2.1]
  · simp only [wp_norm, ct.2.2.2.2.2.1]
  · refine ⟨fun r h => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [wp_norm, ct.1, cu.1]
      · simp only [wp_norm, ct.2.1, cu.2.1]
      · simp only [wp_norm, ct.2.2.1, cu.2.2.1]
      · simp only [wp_norm, ct.2.2.2.1, cu.2.2.2.1]
      · simp only [wp_norm, ct.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.1]
      · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.1]
      · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.2.1]
    · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.2.2.2, cu.2.2.2.2.2.2.2.2.2.2.2]

end Harness.Sha2.HMsg16
