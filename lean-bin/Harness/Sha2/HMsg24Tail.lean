import Harness.Sha2.HMsg24Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg24Enter
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg24
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 10000000 in
theorem toMgf (s0 s : State) (vec : BitVec 64) (m hi : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21d728#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (a0 : s0.spAligned = true) (hs : s.sp = (s0.sp - 400#64)) (hv : calleeSavedVRegs s = calleeSavedVRegs s0)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 m)
    (x20 : s.readReg64 (.gpr 20#5) = vec)
    (x21 : s.readReg64 (.gpr 21#5) = (newPtr1 hi))
    (x24 : s.readReg64 (.gpr 24#5) = 48#64)
    (next : ∀ t : State, t.pc = 0x222f30#64 → t.status = .Running → t.spAligned = true → t.sp = s0.sp →
      t.readReg64 .lr = s0.readReg64 .lr →
      t.readReg64 (.gpr 0#5) = vec →
      t.readReg64 (.gpr 1#5) = (newPtr1 hi) →
      t.readReg64 (.gpr 2#5) = 112#64 →
      t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 m →
      CalleeSavedPreserved s0 t → SepWP Harness.Text.textProg target t
      (Park s0 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Park s0 ∗ F) post := by
  have hcode := hMsg24_hasCode
  unfold Park at next ⊢
  rw [← hs]
  have sp : s.sp + 400#64 = s0.sp := by rw [hs];bv_omega
  clear hs
  wp_sym_steps 12
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · have e : s0.sp - 400#64 = s.sp := by bv_omega
    rw [e];try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa only [wp_norm,sp] using a0
  · simpa only [wp_norm] using sp
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> exact hv

end Harness.Sha2.HMsg24
