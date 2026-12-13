import Harness.Sha2.PrfMsg24Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg24
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 24000000 in
theorem fill (s : State) (hmc : MemcpyOk) (pm : BitVec 64) (rand msg : List (BitVec 8)) (off : Nat)
    (ha : rand.length = 24) (hp : 0 < msg.length) (hf : off+72+msg.length ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21687c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (lr : s.readReg64 .lr = 0x21d26c#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 40#64))
    (x1 : s.readReg64 (.gpr 1#5) = 0#64)
    (x2 : s.readReg64 (.gpr 2#5) = 24#64)
    (x3 : s.readReg64 (.gpr 3#5) = 1#64)
    (x4 : s.readReg64 (.gpr 4#5) = 1#64)
    (x22 : s.readReg64 (.gpr 22#5) = pm)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length)
    (next : ∀ (t : State) (c : Nat), t.pc = 0x21d2b0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      24+msg.length ≤ c → c ≤ 48+msg.length →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length →
      t.readReg64 (.gpr 21#5) = 24#64 →
      KeepRegsV [19#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 c) ∗
       ((s.sp + 48#64) ↦₆₄ (newPtr1 (off+24))) ∗
       ((s.sp + 56#64) ↦₆₄ 24#64) ∗
       ((newPtr1 off) ↦ₛ rand) ∗
       ((newPtr1 (off+24)) ↦ₛ (rand ++ msg)) ∗
       memRegion ((newPtr1 (off+24)) + BitVec.ofNat 64 (24+msg.length)) (c-(24+msg.length)) ∗
       (0x12446a2#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       HeapAt (off+24+c) ∗
       stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 40#64) ↦₆₄ 0#64) ∗
       ((s.sp + 48#64) ↦₆₄ 1#64) ∗
       ((s.sp + 56#64) ↦₆₄ 0#64) ∗
       (0x12446a2#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       HeapAt off ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := prfMsg24_hasCode
  have cap : 24+msg.length ≤ rnc1 24 msg.length 24 ∧ rnc1 24 msg.length 24 ≤ 48+msg.length := by
    unfold rnc1;split <;> split <;> omega
  refine Harness.Sha2.Sched.pre_eq ?_ (Buf.fresh hmc s (s.sp + 40#64) 24 off (by decide) (by omega)
    (((s.sp + 56#64) ↦₆₄ 0#64) ∗
       (0x12446a2#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗ F) 0x21d26c#64 target post hpc hrun hal lr x0 x1 x2 x3 x4 ?_)
  · simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro u up ur ua us cu
  simp only [BitVec.add_assoc,BitVec.reduceAdd]
  wp_sym_steps 6
  refine Mgf.pf (Mgf.f2 (by sep_focus)) (SF.call_memcpy_n hmc _ (newPtr1 off) 0x12446a2#64 rand 24 ha (by decide) _ 0x21d284#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *; simpa [wp_norm] using ua
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro v vp vr va vs cv _
  have v20 : v.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length := by simp only [wp_norm,cv.2.1, cu.2.1,x20]
  have v21 : v.readReg64 (.gpr 21#5) = 0#64 := by simp only [wp_norm,cv.2.2.1]
  have pos : (0#64).ult (BitVec.ofNat 64 msg.length) = true := by
    simp only [BitVec.ult,decide_eq_true_eq];simp;omega
  simp only [wp_norm] at vs
  wp_sym_steps 6
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (call_dr1 (dr1_ok hmc) _ (s.sp + 40#64) (newPtr1 off)
    24 24 msg.length (off+24) rand ha (by decide) (by omega) (by omega) (by omega)
    (((s.sp + 56#64) ↦₆₄ 24#64) ∗
       (0x12446a2#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗ F) 0x21d510#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,vs,us];try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,vr]
  · unfold State.spAligned at *; simpa [wp_norm] using va
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro w wp wr0 wa ws cw
  have w22 : w.readReg64 (.gpr 22#5) = pm := by simp only [wp_norm,cw.2.2.2.1, cv.2.2.2.1, cu.2.2.2.1,x22]
  have w20 : w.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length := by simp only [wp_norm,cw.2.1,v20]
  simp only [wp_norm] at ws
  simp only [State.sp_setPC,State.sp_writeReg64,State.sp_setMem,State.sp_setPState,reduceCtorEq,ite_false,vs,us,BitVec.add_assoc,BitVec.reduceAdd,Nat.sub_self,memRegion_zero,emp_sepConj]
  rw [memRegion_split_le _ msg.length _ (by omega : msg.length ≤ rnc1 24 msg.length 24-24) (by omega)]
  wp_sym_steps 6
  refine Mgf.pf (Mgf.f2 (by sep_focus)) (SF.call_memcpy_n hmc _ ((newPtr1 (off+24)) + 24#64) pm msg msg.length rfl (by omega) _ 0x21d2b0#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,wr0]
  · unfold State.spAligned at *; simpa [wp_norm] using wa
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  refine Harness.Sha2.Sched.pre_eq ?_ (next t (rnc1 24 msg.length 24) tp tr ta ?_ cap.1 cap.2 ?_ ?_ ?_)
  · rw [pointsToBytes_append _ rand msg,ha,Nat.sub_sub]
    simp only [BitVec.ofNat_add,BitVec.add_assoc];try ac_rfl
  · simp only [wp_norm,ts,ws,vs,us]
  · simp only [wp_norm,ct.2.1,w20]
  · simp only [wp_norm,ct.2.2.1]
  refine ⟨fun r h => ?_, trivial, ?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [wp_norm, ct.1, cw.1, cv.1, cu.1]
    · simp only [wp_norm, ct.2.2.2.2.2.1, cw.2.2.2.2.2.1, cv.2.2.2.2.2.1, cu.2.2.2.2.2.1]
    · simp only [wp_norm, ct.2.2.2.2.2.2.1, cw.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.1]
    · simp only [wp_norm, ct.2.2.2.2.2.2.2.1, cw.2.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.1]
    · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.1, cw.2.2.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.1]
    · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.2.1, cw.2.2.2.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.2.1]
    · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.2.2.1, cw.2.2.2.2.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.2.2.1]
  · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.2.2.2, cw.2.2.2.2.2.2.2.2.2.2.2, cv.2.2.2.2.2.2.2.2.2.2.2, cu.2.2.2.2.2.2.2.2.2.2.2]

end Harness.Sha2.PrfMsg24
