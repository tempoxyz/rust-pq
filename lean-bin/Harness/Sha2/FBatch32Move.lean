import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32Pick
import Harness.Sha2.FBatch32ValueSpace
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxRecDepth 6000 in
set_option maxHeartbeats 16000000 in
theorem move (s : State) (d : Info) (a m : Nat) (i : Nat) (hmc : MemcpyOk) (hi : i < m) (hm : m ≤ 128)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229794#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Gather s d a m i)
    (next : ∀ t : State, t.pc = (if i+1 = m then 0x2297bc#64 else 0x229794#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Gather t d a m (i+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + BitVec.ofNat 64 (256+64*i+22)) ↦ₛ leaf d (a+i)) ∗
       ((s.sp + BitVec.ofNat 64 (9472+32*i)) ↦ₛ leaf d (a+i)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + BitVec.ofNat 64 (256+64*i+22)) ↦ₛ leaf d (a+i)) ∗
       memRegion (s.sp + BitVec.ofNat 64 (9472+32*i)) 32 ∗ F) post := by
  have hcode := fBatch32_hasCode
  obtain ⟨x19, x20, x21, x22, x24, x25, x28⟩ := r
  have safe : BitVec.ofNat 64 (32*i) ≠ 4096#64 := by
    intro e;have := congrArg BitVec.toNat e;simp only [BitVec.toNat_ofNat,show (4096#64).toNat = 4096 from rfl,Nat.mod_eq_of_lt (by omega : 32*i < 2^64)] at this;omega
  wp_sym_steps 2
  simp only [beq_iff_eq,safe,ite_false]
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (SF256.call_memcpy_n hmc _ (s.sp + BitVec.ofNat 64 (9472+32*i)) (s.sp + BitVec.ofNat 64 (256+64*i+22))
    (leaf d (a+i)) 32 (leaf_len _ _) (by decide) F 0x2297ac#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp only [wp_norm,BitVec.add_assoc,BitVec.ofNat_add]
  · simp only [wp_norm,BitVec.add_assoc,BitVec.ofNat_add]
  · simp [wp_norm]
  intro u up ur ua us cu _
  have us' : u.sp = s.sp := by simpa only [wp_norm] using us
  have u19 : u.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (32*i) := by simp only [wp_norm,cu.1,x19]
  have u20 : u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (32*m) := by simp only [wp_norm,cu.2.1,x20]
  have u21 : u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m := by simp only [wp_norm,cu.2.2.1,x21]
  have u22 : u.readReg64 (.gpr 22#5) = d.seed := by simp only [wp_norm,cu.2.2.2.1,x22]
  have u24 : u.readReg64 (.gpr 24#5) = (s.sp + BitVec.ofNat 64 (256+64*i+22)) := by simp only [wp_norm,cu.2.2.2.2.2.1,x24]
  have u25 : u.readReg64 (.gpr 25#5) = 3#64 := by simp only [wp_norm,cu.2.2.2.2.2.2.1,x25]
  have u28 : u.readReg64 (.gpr 28#5) = (s.sp + 9472#64) := by simp only [wp_norm,cu.2.2.2.2.2.2.2.2.2.1,x28]
  have inc : BitVec.ofNat 64 (32*i) + 32#64 = BitVec.ofNat 64 (32*(i+1)) := by
    rw [Nat.mul_succ,BitVec.ofNat_add]
  have aux : (s.sp + BitVec.ofNat 64 (256+64*i+22)) + 64#64 = (s.sp + BitVec.ofNat 64 (256+64*(i+1)+22)) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    congr 2 <;> omega
  have stop : BitVec.ofNat 64 (32*m) = BitVec.ofNat 64 (32*(i+1)) ↔ i+1 = m := by
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32*m < 2^64),Nat.mod_eq_of_lt (by omega : 32*(i+1) < 2^64)];omega
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm,stop]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *;simpa [wp_norm] using ua
  · simp [wp_norm,us']
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm,us'] <;>
      first | assumption | exact inc | exact aux | rfl
  · simp only [wp_norm]
    simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) cu).2.2

end Harness.Sha2.FBatch32
