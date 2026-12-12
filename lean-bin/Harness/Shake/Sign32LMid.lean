/- Move the WOTS+ vector into the XMSS append loop; heights are nonzero. -/
import Harness.Shake.Sign32LHead
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc

namespace Harness.Shake.Sign32

arm64_proof_prelude

/-- What the move keeps. -/
abbrev KMV : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5]

set_option maxHeartbeats 8000000 in
theorem lmid (s : State) (cap ptr len a b c : BitVec 64) (hp : Nat) (hp0 : 0 < hp)
    (hp32 : hp < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2300e0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (L : Nat) (hL : L < 2 ^ 32) (hl : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 L)
    (hx29 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 hp)
    (hnext : ∀ s' : State, s'.pc = 0x230100#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 27#5) = len → s'.readReg64 (.gpr 29#5) = 0#64 →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 L → KeepRegsV KMV s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 424#64) ↦₆₄ cap) ∗ ((s.sp + 432#64) ↦₆₄ ptr) ∗ ((s.sp + 440#64) ↦₆₄ len) ∗
         ((s.sp + 512#64) ↦₆₄ cap) ∗ ((s.sp + 520#64) ↦₆₄ ptr) ∗ ((s.sp + 528#64) ↦₆₄ len) ∗
         F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 424#64) ↦₆₄ cap) ∗ ((s.sp + 432#64) ↦₆₄ ptr) ∗ ((s.sp + 440#64) ↦₆₄ len) ∗
       ((s.sp + 512#64) ↦₆₄ a) ∗ ((s.sp + 520#64) ↦₆₄ b) ∗ ((s.sp + 528#64) ↦₆₄ c) ∗
       F) post := by
  have hcode := sign32_hasCode
  have hz : ¬(BitVec.zeroExtend 64 ((BitVec.ofNat 64 hp).truncate 32) == 0#64) = true := by
    simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.truncate, BitVec.toNat_ofNat]; omega
  wp_sym_steps 6
  try simp only [hx29, hz, Bool.false_eq_true, ite_false]
  wp_sym_steps 2
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hl, tr32, s64 L hL]) ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KMV, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]


end Harness.Shake.Sign32
