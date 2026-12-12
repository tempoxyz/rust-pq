import Harness.Sha2.Xpk32Code
import Harness.Shake.Xmss16Node
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Xpk32Regs
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs KeccakBin.Round Harness.Sha2.Sched
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

set_option maxHeartbeats 6000000 in
theorem pro (s : State) (out seed msgp sigp : BitVec 64) (len hp : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 : BitVec 64) (z16 z24 z592 : BitVec 64) (z128 z276 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2273d0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = out)
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 hp)
    (x2 : (s.readReg64 (.gpr 2#5)).truncate 32 = kp)
    (x3 : s.readReg64 (.gpr 3#5) = sigp)
    (x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 len)
    (x5 : s.readReg64 (.gpr 5#5) = msgp)
    (x6 : s.readReg64 (.gpr 6#5) = seed)
    (x7 : s.readReg64 (.gpr 7#5) = tree)
    (next : ∀ t : State, t.pc = 0x22600c#64 → t.status = .Running → t.spAligned = true → t.sp = (s.sp - 4784#64) → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x227420#64 →
      t.readReg64 (.gpr 0#5) = ((s.sp - 4784#64) + 312#64) →
      t.readReg64 (.gpr 1#5) = msgp →
      t.readReg64 (.gpr 24#5) = tree →
      t.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (kp) →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 26#5) = sigp →
      SepWP Harness.Text.textProg target t
      ((((s.sp - 4784#64) + 16#64) ↦₆₄ out) ∗
       (((s.sp - 4784#64) + 24#64) ↦₆₄ seed) ∗
       (((s.sp - 4784#64) + 128#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
       (((s.sp - 4784#64) + 276#64) ↦₃₂ layer) ∗
       (((s.sp - 4784#64) + 592#64) ↦₆₄ 0#64) ∗
       Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
       (s.sp ↦₃₂ layer) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Saved s.sp w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 ∗
       (((s.sp - 4784#64) + 16#64) ↦₆₄ z16) ∗
       (((s.sp - 4784#64) + 24#64) ↦₆₄ z24) ∗
       (((s.sp - 4784#64) + 128#64) ↦₃₂ z128) ∗
       (((s.sp - 4784#64) + 276#64) ↦₃₂ z276) ∗
       (((s.sp - 4784#64) + 592#64) ↦₆₄ z592) ∗
       (s.sp ↦₃₂ layer) ∗ F) post := by
  have hcode := xpk32_hasCode
  simp only [Saved] at next ⊢
  wp_sym_steps 20
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · have eq : (BitVec.ofNat 64 hp).truncate 32 = BitVec.ofNat 32 hp := by
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    simp only [wp_norm,eq]
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  all_goals simp [wp_norm] <;> first | assumption | rw [← x2] | bv_omega

end Harness.Sha2.Xpk32
