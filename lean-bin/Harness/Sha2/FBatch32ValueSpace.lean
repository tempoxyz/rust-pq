import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32Values
import Harness.Sha2.FBatch32Apply
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

theorem zero32 (p : BitVec 64) :
    (p ↦ₛ List.replicate 32 0#8) = (p ↦₆₄ 0#64) ∗
       ((p + 8#64) ↦₆₄ 0#64) ∗
       ((p + 16#64) ↦₆₄ 0#64) ∗
       ((p + 24#64) ↦₆₄ 0#64) := by
  rw [show List.replicate 32 0#8 = unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64))) from rfl]
  simp only [pointsToBytes_append, unpack64_length, BitVec.add_assoc, BitVec.reduceAdd,
    ← pointsTo64_eq_pointsToBytes]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem valueSpace (s : State) (d : Info) (hms : MemsetOk) (m : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228f84#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m)
    (x22 : s.readReg64 (.gpr 22#5) = d.seed)
    (x24 : s.readReg64 (.gpr 24#5) = (s.sp + 256#64))
    (x25 : s.readReg64 (.gpr 25#5) = 3#64)
    (next : ∀ t : State, t.pc = 0x229788#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 22#5) = d.seed →
      t.readReg64 (.gpr 24#5) = (s.sp + 256#64) →
      t.readReg64 (.gpr 25#5) = 3#64 →
      t.readReg64 (.gpr 28#5) = (s.sp + 9472#64) →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 9472#64) ↦ₛ List.replicate 4096 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 9472#64) 4096 ∗ F) post := by
  have hcode := fBatch32_hasCode
  rw [memRegion_split' (b := s.sp + 9472#64) (N := 4096) (n := 8) (k := 4088) (b' := s.sp + 9480#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 9480#64) (N := 4088) (n := 8) (k := 4080) (b' := s.sp + 9488#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 9488#64) (N := 4080) (n := 8) (k := 4072) (b' := s.sp + 9496#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp + 9496#64) (N := 4072) (n := 8) (k := 4064) (b' := s.sp + 9504#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun v3 => ?_
  refine SepWP.exists_elim fun v2 => ?_
  refine SepWP.exists_elim fun v1 => ?_
  refine SepWP.exists_elim fun v0 => ?_
  wp_sym_steps 9
  refine Harness.Sha2.Sched.pre_eq ?_ (Values.ms_gen hms _ (s.sp + 9472#64) 1 (by decide)
    F 0x228fa8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Values.Z,Nat.mul_one,Nat.reduceSub,zero32,BitVec.add_assoc,BitVec.reduceAdd]
    try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua us cu
  have p : u.readReg64 (.gpr 28#5) = (s.sp + 9472#64) := by simp only [wp_norm,cu.2.2.2.2.2.2.2.2.2.1]
  refine Values.allRows hms u (s.sp + 9472#64) F target post up ur ua p ?_
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by simpa only [wp_norm] using ts.trans us)
    ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Values.Z,Nat.reduceMul,Nat.sub_self,memRegion_zero,sepConj_emp]
  · rw [ct.1 21#5 (by decide)];simp only [wp_norm,cu.2.2.1,x21]
  · rw [ct.1 22#5 (by decide)];simp only [wp_norm,cu.2.2.2.1,x22]
  · rw [ct.1 24#5 (by decide)];simp only [wp_norm,cu.2.2.2.2.2.1,x24]
  · rw [ct.1 25#5 (by decide)];simp only [wp_norm,cu.2.2.2.2.2.2.1,x25]
  · rw [ct.1 28#5 (by decide)];simp only [wp_norm,cu.2.2.2.2.2.2.2.2.2.1]
  · simpa only [wp_norm] using ct.2.2.trans (KeepRegsV.of_calleeSaved (rs := []) (by simp) cu).2.2

end Harness.Sha2.FBatch32
