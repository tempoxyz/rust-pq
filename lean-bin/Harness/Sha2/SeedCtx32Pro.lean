import Harness.Sha2.SeedCtx32Code
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Xmss16Frame
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.SeedCtx32
open Harness.Shake.Xmss16
arm64_proof_prelude

theorem pro (hms : MemsetOk) (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2245b4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ sf : State, sf.pc = 0x2245f0#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp - 576#64 →
      sf.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 0#5) →
      sf.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 1#5) →
      sf.readReg64 (.gpr 21#5) = sf.sp + 288#64 →
      calleeSavedVRegs sf = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target sf
        (((sf.sp + 288#64) ↦ₛ List.replicate 192 0#8) ∗ Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 96#64) ↦₆₄ w0) ∗
       ((s.sp - 88#64) ↦₆₄ w1) ∗
       ((s.sp - 80#64) ↦₆₄ w2) ∗
       ((s.sp - 72#64) ↦₆₄ w3) ∗
       ((s.sp - 64#64) ↦₆₄ w4) ∗
       ((s.sp - 56#64) ↦₆₄ w5) ∗
       ((s.sp - 48#64) ↦₆₄ w6) ∗
       ((s.sp - 40#64) ↦₆₄ w7) ∗
       ((s.sp - 32#64) ↦₆₄ w8) ∗
       ((s.sp - 24#64) ↦₆₄ w9) ∗
       ((s.sp - 16#64) ↦₆₄ w10) ∗
       ((s.sp - 8#64) ↦₆₄ w11) ∗
       memRegion (s.sp - 576#64 + 288#64) 192 ∗ F) post := by
  have hcode := seedCtx_hasCode
  wp_sym_steps 15
  wp_reframe [memRegion (s.sp - 576#64 + 288#64) 192]
  refine call_memset hms _ (s.sp - 576#64 + 288#64) 0#8 192 (by decide) _ 0x2245f0#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf pc run al sp hcs _
  obtain ⟨c19,c20,c21,_,_,_,_,_,_,_,_,cv⟩ := hcs
  simp only [wp_norm] at sp c19 c20 c21 cv
  refine Harness.Sha2.Sched.pre_eq ?_ (next sf pc run al sp c19 c20 (by rw [c21,sp]; bv_omega) cv)
  rw [sp]
  simp only [Saved,wp_norm]
  frame_perm

end Harness.Sha2.SeedCtx32
