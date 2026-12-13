import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16Values
import Harness.Sha2.FBatch16Apply
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

theorem zero16 (p : BitVec 64) :
    (p ↦ₛ List.replicate 16 0#8) = (p ↦₆₄ 0#64) ∗
       ((p + 8#64) ↦₆₄ 0#64) := by
  rw [show List.replicate 16 0#8 = unpack64 0#64 ++ (unpack64 0#64) from rfl]
  simp only [pointsToBytes_append, unpack64_length,
    ← pointsTo64_eq_pointsToBytes]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem valueSpace (s : State) (_d : Info) (hms : MemsetOk) (z : Nat) (m : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21b2c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m)
    (x22 : s.readReg64 (.gpr 22#5) = 3#64)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z)
    (x24 : s.readReg64 (.gpr 24#5) = (s.sp + 240#64))
    (next : ∀ t : State, t.pc = 0x21bac0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 22#5) = 3#64 →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z →
      t.readReg64 (.gpr 24#5) = (s.sp + 240#64) →
      t.readReg64 (.gpr 25#5) = (s.sp + 9456#64) →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 9456#64) ↦ₛ List.replicate 2048 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 9456#64) 2048 ∗ F) post := by
  have hcode := fBatch16_hasCode
  rw [memRegion_split' (b := s.sp + 9456#64) (N := 2048) (n := 8) (k := 2040) (b' := s.sp + 9464#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 9464#64) (N := 2040) (n := 8) (k := 2032) (b' := s.sp + 9472#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun v1 => ?_
  refine SepWP.exists_elim fun v0 => ?_
  wp_sym_steps 8
  refine Harness.Sha2.Sched.pre_eq ?_ (Values.ms_gen hms _ (s.sp + 9456#64) 1 (by decide)
    F 0x21b2e0#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Values.Z,Nat.mul_one,Nat.reduceSub,zero16,BitVec.add_assoc,BitVec.reduceAdd]
    try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua us cu
  have p : u.readReg64 (.gpr 25#5) = (s.sp + 9456#64) := by simp only [wp_norm,cu.2.2.2.2.2.2.1]
  refine Values.allRows hms u (s.sp + 9456#64) F target post up ur ua p ?_
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by simpa only [wp_norm] using ts.trans us)
    ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Values.Z,Nat.reduceMul,Nat.sub_self,memRegion_zero,sepConj_emp]
  · rw [ct.1 20#5 (by decide)];simp only [wp_norm,cu.2.1,x20]
  · rw [ct.1 22#5 (by decide)];simp only [wp_norm,cu.2.2.2.1,x22]
  · rw [ct.1 23#5 (by decide)];simp only [wp_norm,cu.2.2.2.2.1,x23]
  · rw [ct.1 24#5 (by decide)];simp only [wp_norm,cu.2.2.2.2.2.1,x24]
  · rw [ct.1 25#5 (by decide)];simp only [wp_norm,cu.2.2.2.2.2.2.1]
  · simpa only [wp_norm] using ct.2.2.trans (KeepRegsV.of_calleeSaved (rs := []) (by simp) cu).2.2

end Harness.Sha2.FBatch16
