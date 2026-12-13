import Harness.Sha2.HMsg16Code
import Harness.Sha2.Grow
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 22000000 in
theorem trio (s : State) (hmc : MemcpyOk) (pr ps pk : BitVec 64) (r seed root : List (BitVec 8)) (off : Nat)
    (hr : r.length = 16) (hs : seed.length = 16) (hk : root.length = 16) (hf : off+112 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21627c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = pr)
    (x27 : s.readReg64 (.gpr 27#5) = ps)
    (x25 : s.readReg64 (.gpr 25#5) = pk)
    (next : ∀ t : State, t.pc = 0x216314#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 8#5) = 16#64 →
      t.readReg64 (.gpr 25#5) = 48#64 →
      t.readReg64 (.gpr 26#5) = (newPtr1 (off+48)) →
      t.readReg64 (.gpr 29#5) = 64#64 →
      KeepRegsV [19#5, 20#5, 22#5, 23#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 8#64) ↦₆₄ (newPtr1 (off+16))) ∗
       ((s.sp + 176#64) ↦₆₄ 64#64) ∗
       ((s.sp + 184#64) ↦₆₄ (newPtr1 (off+48))) ∗
       ((s.sp + 192#64) ↦₆₄ 48#64) ∗
       ((newPtr1 (off+48)) ↦ₛ (r ++ seed ++ root)) ∗
       memRegion ((newPtr1 (off+48)) + 48#64) 16 ∗
       ((newPtr1 off) ↦ₛ r) ∗
       memRegion (newPtr1 (off+16)) 32 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       HeapAt (off+112) ∗
       stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 8#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 192#64) 8 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       HeapAt off ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z192 => ?_
  refine SepWP.exists_elim fun z184 => ?_
  refine SepWP.exists_elim fun z176 => ?_
  refine SepWP.exists_elim fun z8 => ?_
  have hcode := hMsg16_hasCode
  wp_sym_steps 9
  refine Harness.Sha2.Sched.pre_eq ?_ (Buf.fresh hmc _ (s.sp + 176#64) 16 off (by decide) (by omega)
    (((s.sp + 8#64) ↦₆₄ z8) ∗
     ((s.sp + 192#64) ↦₆₄ 0#64) ∗
     (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
     (pk ↦ₛ root) ∗
     F) 0x2162a0#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
  simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setMem,
    reduceCtorEq, ite_false, BitVec.add_assoc, BitVec.reduceAdd]
  have u28 : u.readReg64 (.gpr 28#5) = pr := by simp only [wp_norm, cu.2.2.2.2.2.2.2.2.2.1, x28]
  wp_sym_steps 6
  refine Mgf.pf (Mgf.f2 (by sep_focus)) (SF.call_memcpy_n hmc _ (newPtr1 off) pr r 16 hr (by omega)
    _ 0x2162b8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *; simpa [wp_norm] using ua
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro v vp vr va xvs cv _
  have vs : v.sp = s.sp := by simp only [wp_norm, xvs, us]
  have v26 := cv.2.2.2.2.2.2.2.1
  simp only [wp_norm] at v26
  wp_sym_steps 6
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (Buf.extend hmc _ (s.sp + 176#64) (newPtr1 off) r 16 16 (off+16) hr (by decide) (by decide) (by omega)
    (((s.sp + 8#64) ↦₆₄ (newPtr1 off)) ∗
     ((s.sp + 192#64) ↦₆₄ 16#64) ∗
     (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
     (pk ↦ₛ root) ∗
     F) 0x216514#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, vs]; try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,vr]
  · unfold State.spAligned at *; simpa [wp_norm] using va
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro w wp wr wa xws cw
  have ws : w.sp = s.sp := by simp only [wp_norm, xws, vs]
  simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setMem, State.sp_setPState,
    reduceCtorEq, ite_false, vs, BitVec.add_assoc, BitVec.reduceAdd]
  have w27 : w.readReg64 (.gpr 27#5) = ps := by simp only [wp_norm, cw.2.2.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.1, x27]
  wp_sym_steps 9
  refine Mgf.pf (Mgf.f2 (by sep_focus)) (SF.call_memcpy_n hmc _ ((newPtr1 (off+16)) + 16#64) ps seed 16 hs (by omega)
    _ 0x2162e4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,wr]
  · unfold State.spAligned at *; simpa [wp_norm] using wa
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro d dp dr da xds cd _
  have ds : d.sp = s.sp := by simp only [wp_norm, xds, ws]
  have d28 := cd.2.2.2.2.2.2.2.2.2.1
  have d29 := cd.2.2.2.2.2.2.2.2.2.2.1
  simp only [wp_norm] at d28 d29
  have he : (r ++ seed).length = 32 := by rw [List.length_append,hr,hs]
  wp_sym_steps 5
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (Buf.double hmc _ (s.sp + 176#64) (newPtr1 (off+16)) (r ++ seed) 32 32 16 (off+48) he
    (by decide) (by decide) (by decide) (by omega)
    (((s.sp + 8#64) ↦₆₄ (newPtr1 (off+16))) ∗
     ((s.sp + 192#64) ↦₆₄ 32#64) ∗
     ((newPtr1 off) ↦ₛ r) ∗
     (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
     (pk ↦ₛ root) ∗
     F) 0x21653c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [pointsToBytes_append,hr]; simp only [wp_norm, ds,Nat.add_assoc,Nat.reduceAdd,memRegion_zero,emp_sepConj]; try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,dr]
  · unfold State.spAligned at *; simpa [wp_norm] using da
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro e ep er ea xes ce
  have es : e.sp = s.sp := by simp only [wp_norm, xes, ds]
  simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setMem, State.sp_setPState,
    reduceCtorEq, ite_false, ds]
  simp only [Nat.reduceMul,Nat.reduceSub]
  rw [show memRegion ((newPtr1 (off+48)) + 32#64) 32 = _ from
    memRegion_split _ 16 16 (by decide)]
  rw [BitVec.add_assoc (newPtr1 (off+48)) 32#64 16#64]
  simp only [BitVec.add_assoc s.sp,BitVec.reduceAdd]
  have e25 : e.readReg64 (.gpr 25#5) = pk := by simp only [wp_norm, ce.2.2.2.2.2.2.1, cd.2.2.2.2.2.2.1, cw.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.1, x25]
  wp_sym_steps 7
  refine Mgf.pf (Mgf.f2 (by sep_focus)) (SF.call_memcpy_n hmc _ ((newPtr1 (off+48)) + 32#64) pk root 16 hk (by omega)
    _ 0x216308#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,er]
  · unfold State.spAligned at *; simpa [wp_norm] using ea
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro f fp fr fa xfs cf _
  have fs : f.sp = s.sp := by simp only [wp_norm, xfs, es]
  have f27 := cf.2.2.2.2.2.2.2.2.1
  have f26 := cf.2.2.2.2.2.2.2.1
  have f29 := cf.2.2.2.2.2.2.2.2.2.2.1
  simp only [wp_norm] at f27 f26 f29
  wp_sym_steps 3
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [pointsToBytes_append,he]
    simp only [wp_norm, Nat.add_assoc,Nat.reduceAdd];try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,fr]
  · unfold State.spAligned at *; simpa [wp_norm] using fa
  · simp [wp_norm,fs]
  · simp [wp_norm]
  · simp [wp_norm]
  · exact f26
  · exact f29
  · refine ⟨fun r h => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · simp only [wp_norm, cf.1, ce.1, cd.1, cw.1, cv.1, cu.1]
      · simp only [wp_norm, cf.2.1, ce.2.1, cd.2.1, cw.2.1, cv.2.1, cu.2.1]
      · simp only [wp_norm, cf.2.2.2.1, ce.2.2.2.1, cd.2.2.2.1, cw.2.2.2.1, cv.2.2.2.1, cu.2.2.2.1]
      · simp only [wp_norm, cf.2.2.2.2.1, ce.2.2.2.2.1, cd.2.2.2.2.1, cw.2.2.2.2.1, cv.2.2.2.2.1, cu.2.2.2.2.1]
      · simp only [wp_norm, cf.2.2.2.2.2.1, ce.2.2.2.2.2.1, cd.2.2.2.2.2.1, cw.2.2.2.2.2.1, cv.2.2.2.2.2.1, cu.2.2.2.2.2.1]
    · simp only [wp_norm, cf.2.2.2.2.2.2.2.2.2.2.2, ce.2.2.2.2.2.2.2.2.2.2.2, cd.2.2.2.2.2.2.2.2.2.2.2, cw.2.2.2.2.2.2.2.2.2.2.2, cv.2.2.2.2.2.2.2.2.2.2.2, cu.2.2.2.2.2.2.2.2.2.2.2]

end Harness.Sha2.HMsg16
