import Harness.Sha2.SeedCtx24Round
open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched Harness.Sha2.SF256

namespace Harness.Sha2.SeedCtx24

arm64_proof_prelude

/-- `H^(0)` as the working-variable tuple. -/
abbrev st0 : Spec.SHA256.State :=
  (0x6a09e667#32, 0xbb67ae85#32, 0x3c6ef372#32, 0xa54ff53a#32, 0x510e527f#32, 0x9b05688c#32,
    0x1f83d9ab#32, 0x5be0cd19#32)

/-- The copy of `H^(0)` the loop leaves alone, for the add-back. -/
def HC (s : State) : Prop :=
  s.readReg64 (.gpr 13#5) = 0x6a09e667#64 ∧ s.readReg64 (.gpr 11#5) = 0xbb67ae85#64 ∧
  s.readReg64 (.gpr 16#5) = 0x3c6ef372#64 ∧ s.readReg64 (.gpr 9#5) = 0xa54ff53a#64 ∧
  s.readReg64 (.gpr 12#5) = 0x510e527f#64 ∧ s.readReg64 (.gpr 8#5) = 0x9b05688c#64 ∧
  s.readReg64 (.gpr 14#5) = 0x1f83d9ab#64 ∧ s.readReg64 (.gpr 10#5) = 0x5be0cd19#64

theorem HC.of_keep {s s' : State} (h : HC s) (hk : KeepRegs RK s s') : HC s' := by
  obtain ⟨h13, h11, h15, h9, h12, h8, h14, h10⟩ := h
  exact ⟨(hk.1 13#5 (by decide)).trans h13, (hk.1 11#5 (by decide)).trans h11,
    (hk.1 16#5 (by decide)).trans h15, (hk.1 9#5 (by decide)).trans h9,
    (hk.1 12#5 (by decide)).trans h12, (hk.1 8#5 (by decide)).trans h8,
    (hk.1 14#5 (by decide)).trans h14, (hk.1 10#5 (by decide)).trans h10⟩

set_option maxHeartbeats 16000000 in
/-- The setup before the round loop. -/
theorem init (s : State) (P : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21da64#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x21daf4#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 3#5) = 0x200708#64 →
      s'.readReg64 (.gpr 4#5) = s.sp + 208#64 →
      s'.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (4 * 0) → RegsC s' st0 → HC s' →
      KeepRegs [20#5, 19#5, 23#5, 24#5, 22#5, 26#5, 27#5, 28#5, 29#5, 30#5] s s' →
      SepWP Harness.Text.textProg target s' P post) :
    SepWP Harness.Text.textProg target s P post := by
  have hcode := seedCtx_hasCode
  wp_sym_steps 36
  refine hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> decide
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.SeedCtx24
