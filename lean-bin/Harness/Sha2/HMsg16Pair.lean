import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem pair (s : State) (hmc : MemcpyOk) (vec pr ps pk pm : BitVec 64) (m len : Nat)
    (r seed : List (BitVec 8)) (off : Nat) (hr : r.length = 16) (hs : seed.length = 16) (hf : off+48 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21687c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (lr : s.readReg64 .lr = 0x215d80#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 88#64))
    (x1 : s.readReg64 (.gpr 1#5) = 0#64)
    (x2 : s.readReg64 (.gpr 2#5) = 16#64)
    (x3 : s.readReg64 (.gpr 3#5) = 1#64)
    (x4 : s.readReg64 (.gpr 4#5) = 1#64)
    (x28 : s.readReg64 (.gpr 28#5) = pr)
    (x27 : s.readReg64 (.gpr 27#5) = ps)
    (x25 : s.readReg64 (.gpr 25#5) = pk)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len)
    (x23 : s.readReg64 (.gpr 23#5) = pm)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m)
    (x19 : s.readReg64 (.gpr 19#5) = vec)
    (next : ∀ t : State, t.pc = 0x215dbc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 28#5) = pr →
      t.readReg64 (.gpr 27#5) = ps →
      t.readReg64 (.gpr 25#5) = pk →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 23#5) = pm →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 19#5) = vec →
      t.readReg64 (.gpr 24#5) = 16#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 88#64) ↦₆₄ 32#64) ∗
       ((s.sp + 96#64) ↦₆₄ (newPtr1 (off+16))) ∗
       ((s.sp + 104#64) ↦₆₄ 16#64) ∗
       ((newPtr1 off) ↦ₛ r) ∗
       ((newPtr1 (off+16)) ↦ₛ (r ++ seed)) ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       HeapAt (off+48) ∗
       stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 88#64) ↦₆₄ 0#64) ∗
       ((s.sp + 96#64) ↦₆₄ 1#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0#64) ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       HeapAt off ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := hMsg16_hasCode
  refine Harness.Sha2.Sched.pre_eq ?_ (Buf.fresh hmc s (s.sp + 88#64) 16 off (by decide) (by omega)
    (((s.sp + 104#64) ↦₆₄ 0#64) ∗ (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗ F) 0x215d80#64 target post hpc hrun hal lr x0 x1 x2 x3 x4 ?_)
  · simp only [BitVec.add_assoc,BitVec.reduceAdd]; frame_perm
  intro u up ur ua us cu
  have u28 := (cu.2.2.2.2.2.2.2.2.2.1.trans x28)

  simp only [BitVec.add_assoc,BitVec.reduceAdd]
  wp_sym_steps 5
  refine Mgf.pf (Mgf.f2 (by sep_focus)) (SF.call_memcpy_n hmc _ (newPtr1 off) pr r 16 hr (by decide) _ 0x215d94#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *; simpa [wp_norm] using ua
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro v vp vr va vs cv _
  have v24 := cv.2.2.2.2.2.1
  simp only [wp_norm] at v24 vs

  wp_sym_steps 6
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (Buf.extend hmc _ (s.sp + 88#64) (newPtr1 off) r 16 16 (off+16) hr
    (by decide) (by decide) (by omega)
    (((s.sp + 104#64) ↦₆₄ 16#64) ∗ (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗ F)
    0x2164f4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, vs, us]; try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,vr]
  · unfold State.spAligned at *; simpa [wp_norm] using va
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro w wp wr' wa ws cw
  simp only [wp_norm] at ws
  have w27 : w.readReg64 (.gpr 27#5) = ps := by
    simp only [cw.2.2.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.1, wp_norm, x27]
  simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setMem, State.sp_setPState,
    reduceCtorEq, ite_false, vs, us, BitVec.add_assoc,BitVec.reduceAdd]
  wp_sym_steps 6
  refine Mgf.pf (Mgf.f2 (by sep_focus)) (SF.call_memcpy_n hmc _ ((newPtr1 (off+16)) + 16#64) ps seed 16 hs (by decide) _ 0x215dbc#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,wr']
  · unfold State.spAligned at *; simpa [wp_norm] using wa
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

  intro t tp tr ta ts ct _
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [pointsToBytes_append,hr]
    simp only [Nat.add_assoc,Nat.reduceAdd]; frame_perm
  · simp only [wp_norm] at ts;rw [ts,ws,vs,us]
  · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.2.1, cw.2.2.2.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.2.1, x28]
  · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.1, cw.2.2.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.1, x27]
  · simp only [wp_norm, ct.2.2.2.2.2.2.1, cw.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.1, x25]
  · simp only [wp_norm, ct.2.2.2.1, cw.2.2.2.1, cv.2.2.2.1, cu.2.2.2.1, x22]
  · simp only [wp_norm, ct.2.2.2.2.1, cw.2.2.2.2.1, cv.2.2.2.2.1, cu.2.2.2.2.1, x23]
  · simp only [wp_norm, ct.2.1, cw.2.1, cv.2.1, cu.2.1, x20]
  · simp only [wp_norm, ct.1, cw.1, cv.1, cu.1, x19]
  · simp only [wp_norm, ct.2.2.2.2.2.1]
  · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.2.2.2, cw.2.2.2.2.2.2.2.2.2.2.2, cv.2.2.2.2.2.2.2.2.2.2.2, cu.2.2.2.2.2.2.2.2.2.2.2]

end Harness.Sha2.HMsg16
