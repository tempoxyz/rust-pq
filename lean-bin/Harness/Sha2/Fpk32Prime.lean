import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Moves
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

set_option maxRecDepth 48000 in
set_option maxHeartbeats 56000000 in
theorem place (s : State) (d : Args) (hms : MemsetOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22591c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = (s.sp + 248#64))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x225934#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 2768#64) →
      t.readReg64 (.gpr 20#5) = (s.sp + 248#64) →
      t.readReg64 (.gpr 21#5) = (s.sp + 270#64) →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 2800#64) 1088 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 2800#64) 1088 ∗ F) post := by
  have hcode := fpk32_hasCode
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memset hms _ (s.sp + 2800#64) 0#8 1088 (by decide)
    (F) 0x225934#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  refine SepWP.weaken_pre (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length
    (List.length_replicate (n := 1088) (a := 0#8)))) (next t tp tr ta (by simp only [wp_norm,ts]) ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm,ct.1]
  · simp [wp_norm,ct.2.1,x20]
  · simp [wp_norm,ct.2.2.1]
  · simp [wp_norm,ct.2.2.2.2.2.2.1,x25]
  · simp [wp_norm,ct.2.2.2.2.2.2.2.2.2.1,x28]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2

set_option maxHeartbeats 30000000 in
theorem prime (s : State) (d : Args) (hms : MemsetOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22591c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = (s.sp + 248#64))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x225934#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 2768#64) →
      t.readReg64 (.gpr 20#5) = (s.sp + 248#64) →
      t.readReg64 (.gpr 21#5) = (s.sp + 270#64) →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 2800#64) 1088 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 2800#64) 1088 ∗ F) post := by
  exact place s d hms  F target post hpc hrun hal x20 x25 x28 next

end Harness.Sha2.Fpk32
