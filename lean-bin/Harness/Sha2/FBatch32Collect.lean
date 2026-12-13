import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32Move
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem collect (d : Info) (a m : Nat) (hm : m ≤ 128) (hmc : MemcpyOk) (l : Nat) :
    ∀ (i : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    i + l = m → s.pc = (if i = m then 0x2297bc#64 else 0x229794#64) →
    s.status = .Running → s.spAligned = true → Gather s d a m i →
    (∀ t : State, t.pc = 0x2297bc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Gather t d a m m → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 256#64) ↦ₛ rows (hashed d) a m) ∗
       ((s.sp + 9472#64) ↦ₛ rows (leaf d) a m) ∗
       memRegion (s.sp + BitVec.ofNat 64 (9472+32*m)) (32*(128-m)) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 256#64) ↦ₛ rows (hashed d) a m) ∗
       ((s.sp + 9472#64) ↦ₛ rows (leaf d) a i) ∗
       memRegion (s.sp + BitVec.ofNat 64 (9472+32*i)) (32*(128-i)) ∗ F) post := by
  induction l with
  | zero =>
    intro i s F target post hl hp hr ha r next
    rw [Nat.add_zero] at hl
    subst i
    simp only [ite_true] at hp
    exact next s hp hr ha rfl r rfl
  | succ l ih =>
    intro i s F target post hl hp hr ha r next
    have hi : i < m := by omega
    have h128 := Nat.lt_of_lt_of_le hi hm
    rw [ite_eq_right (by omega : i ≠ m)] at hp
    rw [splitLeaves _ _ h128,payload _ _ _ _ _ hi]
    refine Harness.Sha2.Sched.pre_eq ?_ (move s d a m i hmc hi hm
      (((s.sp + 9472#64) ↦ₛ rows (leaf d) a i) ∗
       memRegion (s.sp + BitVec.ofNat 64 (9472+32*(i+1))) (32*(128-(i+1))) ∗
       ((s.sp + 256#64) ↦ₛ (rows (hashed d) a m).take (64*i+22)) ∗
       (((s.sp + 256#64) + BitVec.ofNat 64 (64*i+22+32)) ↦ₛ (rows (hashed d) a m).drop (64*i+22+32)) ∗ F) target post hp hr ha r ?_)
    · frame_perm
    intro u up ur ua us ru cu
    refine Harness.Sha2.Sched.pre_eq ?_ (ih (i+1) u F target post (by omega) up ur ua ru ?_)
    · rw [us,appendLeaf,payload _ _ _ _ _ hi];frame_perm
    · rw [us]
      intro t tp tr ta ts rt ct
      exact next t tp tr ta ts rt (ct.trans cu)

set_option maxHeartbeats 12000000 in
theorem gather (s : State) (d : Info) (a m : Nat) (hp : 0 < m) (hm : m ≤ 128) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x229788#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m)
    (x22 : s.readReg64 (.gpr 22#5) = d.seed)
    (x24 : s.readReg64 (.gpr 24#5) = (s.sp + 256#64))
    (x25 : s.readReg64 (.gpr 25#5) = 3#64)
    (x28 : s.readReg64 (.gpr 28#5) = (s.sp + 9472#64))
    (next : ∀ t : State, t.pc = 0x2297bc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 22#5) = d.seed →
      t.readReg64 (.gpr 25#5) = 3#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 256#64) ↦ₛ rows (hashed d) a m) ∗
       ((s.sp + 9472#64) ↦ₛ rows (leaf d) a m) ∗
       memRegion (s.sp + BitVec.ofNat 64 (9472+32*m)) (32*(128-m)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 256#64) ↦ₛ rows (hashed d) a m) ∗
       memRegion (s.sp + 9472#64) 4096 ∗ F) post := by
  have hcode := fBatch32_hasCode
  wp_sym_steps 3
  refine Harness.Sha2.Sched.pre_eq ?_ (collect d a m hm hmc m 0 _ F target post (Nat.zero_add _) ?_ ?_ ?_ ?_ ?_)
  · rw [show rows (leaf d) a 0 = [] from rfl,pointsToBytes_nil,emp_sepConj]
    simp only [wp_norm,Nat.mul_zero,Nat.add_zero,Nat.sub_zero,Nat.reduceMul]
  · simp [wp_norm,show 0 ≠ m by omega]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm,Nat.mul_zero,Nat.add_zero] <;>
      first | assumption | rfl | bv_omega
  intro t tp tr ta ts rt ct
  obtain ⟨t19, t20, t21, t22, t24, t25, t28⟩ := rt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by simpa only [wp_norm] using ts) t21 t22 t25 (by simpa only [wp_norm] using ct))
  simp only [wp_norm]

end Harness.Sha2.FBatch32
