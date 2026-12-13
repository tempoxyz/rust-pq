import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.Grow
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem trim (s : State) (hmc : MemcpyOk) (vec dst : BitVec 64) (data : List (BitVec 8)) (m off : Nat)
    (hm : 8 ≤ m) (hlen : m ≤ data.length) (hf : off+m ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216498#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = vec)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m)
    (x24 : s.readReg64 (.gpr 24#5) = dst)
    (next : ∀ t : State, t.pc = 0x2164d0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = vec →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 21#5) = 0#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 176#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       ((s.sp + 184#64) ↦₆₄ (newPtr1 off)) ∗
       ((s.sp + 192#64) ↦₆₄ 0#64) ∗
       ((newPtr1 off) ↦ₛ data.take m) ∗
       (dst ↦ₛ data) ∗
       HeapAt (off+m) ∗
       stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 176#64) 24 ∗
       (dst ↦ₛ data) ∗
       HeapAt off ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := hMsg16_hasCode
  rw [memRegion_split' (b := (s.sp + 176#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 184#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight,sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z2 => SepWP.exists_elim fun z1 => SepWP.exists_elim fun z0 => ?_

  simp only [sepConj_assoc]
  wp_sym_steps 9
  refine Harness.Sha2.Sched.pre_eq ?_ (Buf.fresh hmc _ (s.sp + 176#64) m off hm hf
    (((s.sp + 192#64) ↦₆₄ 0#64) ∗
     (dst ↦ₛ data) ∗
     F) 0x2164bc#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
  have u19 := cu.1
  have u20 := cu.2.1
  have u24 := cu.2.2.2.2.2.1
  simp only [wp_norm] at u19 u20 u24
  simp only [State.sp_setPC,State.sp_writeReg64,State.sp_setMem,reduceCtorEq,ite_false,
    BitVec.add_assoc,BitVec.reduceAdd]
  rw [Mgf.split_take dst data m hlen]
  have take : (data.take m).length = m := by rw [List.length_take,Nat.min_eq_left hlen]
  wp_sym_steps 5
  refine Mgf.pf (Mgf.f2 (by sep_focus)) (SF.call_memcpy_n hmc _ (newPtr1 off) dst (data.take m) m take (by omega)
    _ 0x2164d0#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *; simpa [wp_norm] using ua
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta xts ct _
  have ts : t.sp = s.sp := by simp only [wp_norm, xts, us]

  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ?_ ?_ ?_ ?_)
  · rw [Mgf.split_take dst data m hlen];try frame_perm
  · simp only [wp_norm, ct.1, cu.1, x19]
  · simp only [wp_norm, ct.2.1, cu.2.1, x20]
  · simp only [wp_norm, ct.2.2.1]
  · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.2.2.2, cu.2.2.2.2.2.2.2.2.2.2.2]

end Harness.Sha2.HMsg16
