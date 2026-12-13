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
theorem reserveCtr (s : State) (hmc : MemcpyOk) (seedp : BitVec 64) (seed : List (BitVec 8)) (off : Nat)
    (hs : seed.length = 64) (hf : off+192 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216398#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = seedp)
    (x22 : s.readReg64 (.gpr 22#5) = 64#64)
    (x28 : s.readReg64 (.gpr 28#5) = 1#64)
    (next : ∀ t : State, t.pc = 0x2163e4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 26#5) = (newPtr1 (off+64)) →
      t.readReg64 (.gpr 1#5) = 64#64 →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 144#64) 24 ∗
       (seedp ↦ₛ seed) ∗
       ((newPtr1 (off+64)) ↦ₛ seed) ∗
       memRegion ((newPtr1 (off+64)) + 64#64) 4 ∗
       HeapAt (off+192) ∗
       stackFrameAt s.sp 112 ∗
       anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 144#64) 24 ∗
       (seedp ↦ₛ seed) ∗
       HeapAt off ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := hMsg16_hasCode
  rw [memRegion_split' (b := (s.sp + 144#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 152#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight,sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z2 => SepWP.exists_elim fun z1 => SepWP.exists_elim fun z0 => ?_

  simp only [sepConj_assoc]
  wp_sym_steps 8
  refine Harness.Sha2.Sched.pre_eq ?_ (Buf.fresh hmc _ (s.sp + 144#64) 64 off (by decide) (by omega)
    (((s.sp + 160#64) ↦₆₄ 0#64) ∗
     (seedp ↦ₛ seed) ∗
     F) 0x2163b8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,HeapAt]; try ac_rfl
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
  have u21 := cu.2.2.1
  have u22 := cu.2.2.2.1
  simp only [wp_norm] at u21 u22
  simp only [State.sp_setPC, State.sp_writeReg64, State.sp_setMem, reduceCtorEq,ite_false,BitVec.add_assoc,BitVec.reduceAdd]
  wp_sym_steps 5
  refine Mgf.pf (Mgf.f2 (by sep_focus)) (SF.call_memcpy_n hmc _ (newPtr1 off) seedp seed 64 hs (by omega)
    _ 0x2163cc#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *; simpa [wp_norm] using ua
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro v vp vr va xvs cv _
  have vs : v.sp = s.sp := by simp only [wp_norm, xvs, us]

  have v22 : v.readReg64 (.gpr 22#5) = 64#64 := by simp only [wp_norm, cv.2.2.2.1, cu.2.2.2.1, x22]
  have v29 : v.readReg64 (.gpr 29#5) = 0#64 := by simp only [wp_norm, cv.2.2.2.2.2.2.2.2.2.2.1]

  wp_sym_steps 6
  wp_sym_steps 5
  refine Harness.Sha2.Sched.pre_eq ?_ (call_dr1 (dr1_ok hmc) _ (s.sp + 144#64) (newPtr1 off) 64 64 4 (off+64) seed hs (by decide) (by decide) (by omega) (by rw [show rnc1 64 4 64 = 128 by decide];omega)
    (((s.sp + 160#64) ↦₆₄ 64#64) ∗
     (seedp ↦ₛ seed) ∗
     F) 0x216470#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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

  simp only [show rnc1 64 4 64 = 128 by decide,Nat.sub_self,memRegion_zero,emp_sepConj,Nat.reduceSub, Nat.add_assoc, Nat.reduceAdd,
    State.sp_setPC,State.sp_writeReg64,State.sp_setMem,State.sp_setPState,reduceCtorEq,ite_false,
    BitVec.add_assoc,BitVec.reduceAdd,vs]
  wp_sym_steps 2
  refine SepWP.weaken_pre ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · have hx := Mgf.cells24 (s.sp + 144#64) 128#64 (newPtr1 (off+64)) 64#64
    simp only [BitVec.add_assoc s.sp,BitVec.reduceAdd] at hx
    refine Mgf.ent1 (A := ((s.sp + 144#64) ↦₆₄ 128#64) ∗
       ((s.sp + 152#64) ↦₆₄ (newPtr1 (off+64))) ∗
       ((s.sp + 160#64) ↦₆₄ 64#64)) (by sep_focus) hx ?_
    rw [← BitVec.add_assoc 2377272#64 (BitVec.ofNat 64 (off+64)) 64#64,memRegion_split_le ((newPtr1 (off+64)) + 64#64) 4 64 (by decide) (by decide)]
    refine Mgf.ent1 (A := ((newPtr1 off) ↦ₛ seed) ∗ memRegion ((newPtr1 (off+64)) + 64#64 + 4#64) (64-4))
      (by sep_focus) (entails_anyHeap _) ?_
    exact Entails.of_eq (by frame_perm)
  · simp [wp_norm]
  · simp [wp_norm,wr]
  · unfold State.spAligned at *; simpa [wp_norm] using wa
  · simp [wp_norm,ws]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r h => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [wp_norm, cw.1, cv.1, cu.1]
      · simp only [wp_norm, cw.2.1, cv.2.1, cu.2.1]
      · simp only [wp_norm, cw.2.2.1, cv.2.2.1, cu.2.2.1]
      · simp only [wp_norm, cw.2.2.2.1, cv.2.2.2.1, cu.2.2.2.1]
      · simp only [wp_norm, cw.2.2.2.2.1, cv.2.2.2.2.1, cu.2.2.2.2.1]
      · simp only [wp_norm, cw.2.2.2.2.2.1, cv.2.2.2.2.2.1, cu.2.2.2.2.2.1]
      · simp only [wp_norm, cw.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.1]
      · simp only [wp_norm, cw.2.2.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.1]
      · simp only [wp_norm, cw.2.2.2.2.2.2.2.2.2.1, cv.2.2.2.2.2.2.2.2.2.1, cu.2.2.2.2.2.2.2.2.2.1]
    · simp only [wp_norm, cw.2.2.2.2.2.2.2.2.2.2.2, cv.2.2.2.2.2.2.2.2.2.2.2, cu.2.2.2.2.2.2.2.2.2.2.2]

end Harness.Sha2.HMsg16
