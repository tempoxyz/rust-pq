/-
sha256_from's prologue (0x21a194 to the first block or the tail): the frame opened, the callee-saved
registers stored, out/pre/msg/len spilled and the state words loaded into registers.
-/
import Harness.Sha2.Sha256FromL1
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SF256
open Harness.Sha2.Sched

arm64_proof_prelude

/-- The initial state is either a writable chaining state or the
read-only IV mapped from the ELF. -/
def stateWord (ro : Bool) (p : BitVec 64) (v : BitVec 32) : SepProp :=
  if ro then p ↦₃₂ᵣ v else p ↦₃₂ v

set_option maxHeartbeats 32000000 in
theorem pro (ro : Bool) (s : State) (stp : BitVec 64) (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) (len : Nat)
    (hlen : len < 2 ^ 64) (c24 c40 c48 c56 : BitVec 64)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a194#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx1 : s.readReg64 (.gpr 1#5) = stp) (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 len)
    (hnext : ∀ s1 : State,
      s1.pc = (if 64 ≤ len then 0x21a1ec#64 else 0x21a2e4#64) → s1.status = .Running →
      s1.spAligned = true → s1.sp = s.sp - 416#64 →
      s1.readReg64 (.gpr 2#5) = BitVec.ofNat 64 len →
      (64 ≤ len → s1.readReg64 (.gpr 12#5) = 64#64 ∧ s1.readReg64 (.gpr 22#5) = s.sp - 416#64 + 64#64) →
      s1.readReg64 (.gpr 20#5) = 0x200708#64 → s1.readReg64 (.gpr 21#5) = 0#64 →
      StR s1 [a0, a1, a2, a3, a4, a5, a6, a7] →
      calleeSavedVRegs s1 = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s1
        (((s.sp - 416#64 + 24#64) ↦₆₄ s.readReg64 (.gpr 0#5)) ∗
         ((s.sp - 416#64 + 40#64) ↦₆₄ s.readReg64 (.gpr 2#5)) ∗
         ((s.sp - 416#64 + 48#64) ↦₆₄ s.readReg64 (.gpr 3#5)) ∗
         ((s.sp - 416#64 + 56#64) ↦₆₄ BitVec.ofNat 64 len) ∗
         ((s.sp - 416#64 + 320#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
         ((s.sp - 416#64 + 328#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 416#64 + 336#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗
         ((s.sp - 416#64 + 344#64) ↦₆₄ s.readReg64 (.gpr 27#5)) ∗
         ((s.sp - 416#64 + 352#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
         ((s.sp - 416#64 + 360#64) ↦₆₄ s.readReg64 (.gpr 25#5)) ∗
         ((s.sp - 416#64 + 368#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗
         ((s.sp - 416#64 + 376#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
         ((s.sp - 416#64 + 384#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
         ((s.sp - 416#64 + 392#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
         ((s.sp - 416#64 + 400#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
         ((s.sp - 416#64 + 408#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗
         (stateWord ro stp a0) ∗ (stateWord ro (stp + 4#64) a1) ∗ (stateWord ro (stp + 8#64) a2) ∗ (stateWord ro (stp + 12#64) a3) ∗
         (stateWord ro (stp + 16#64) a4) ∗ (stateWord ro (stp + 20#64) a5) ∗ (stateWord ro (stp + 24#64) a6) ∗
         (stateWord ro (stp + 28#64) a7) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 416#64 + 24#64) ↦₆₄ c24) ∗ ((s.sp - 416#64 + 40#64) ↦₆₄ c40) ∗
       ((s.sp - 416#64 + 48#64) ↦₆₄ c48) ∗ ((s.sp - 416#64 + 56#64) ↦₆₄ c56) ∗
       ((s.sp - 416#64 + 320#64) ↦₆₄ d0) ∗ ((s.sp - 416#64 + 328#64) ↦₆₄ d1) ∗
       ((s.sp - 416#64 + 336#64) ↦₆₄ d2) ∗ ((s.sp - 416#64 + 344#64) ↦₆₄ d3) ∗
       ((s.sp - 416#64 + 352#64) ↦₆₄ d4) ∗ ((s.sp - 416#64 + 360#64) ↦₆₄ d5) ∗
       ((s.sp - 416#64 + 368#64) ↦₆₄ d6) ∗ ((s.sp - 416#64 + 376#64) ↦₆₄ d7) ∗
       ((s.sp - 416#64 + 384#64) ↦₆₄ d8) ∗ ((s.sp - 416#64 + 392#64) ↦₆₄ d9) ∗
       ((s.sp - 416#64 + 400#64) ↦₆₄ d10) ∗ ((s.sp - 416#64 + 408#64) ↦₆₄ d11) ∗
       (stateWord ro stp a0) ∗ (stateWord ro (stp + 4#64) a1) ∗ (stateWord ro (stp + 8#64) a2) ∗ (stateWord ro (stp + 12#64) a3) ∗
       (stateWord ro (stp + 16#64) a4) ∗ (stateWord ro (stp + 20#64) a5) ∗ (stateWord ro (stp + 24#64) a6) ∗
       (stateWord ro (stp + 28#64) a7) ∗ F) post := by
  have hcode := sf256_hasCode
  have hu := ule_iff 64 len (by decide) hlen
  have hv := ult_iff len 64 hlen (by decide)
  subst hx1
  cases ro <;> (
    simp only [stateWord, Bool.false_eq_true, ite_true, ite_false] at hnext ⊢
    wp_sym_steps 10
    wp_step
    wp_step
    wp_step
    wp_step
    wp_sym_steps 5
    by_cases h : 64 ≤ len
    · wp_sym_steps 3
      refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp [wp_norm, h]
      · simp [wp_norm, hrun]
      · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
      · simp [wp_norm]
      · simp [wp_norm]
      · intro _; constructor <;> simp [wp_norm]
      · simp [wp_norm]
      · simp [wp_norm]
      · rw [StR_lit]; simp [wp_norm]
      · simp [wp_norm]
    · wp_sym_steps 1
      refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · simp [wp_norm, h]
      · simp [wp_norm, hrun]
      · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
      · simp [wp_norm]
      · simp [wp_norm]
      · intro h'; exact absurd h' h
      · simp [wp_norm]
      · simp [wp_norm]
      · rw [StR_lit]; simp [wp_norm]
      · simp [wp_norm]
  )

end Harness.Sha2.SF256
