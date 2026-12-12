/- Advance the tree, leaf and layer counters; both paths of the final loop test. -/
import Harness.Shake.Sign32LPush
import Harness.Shake.Sign16HtLoop
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.Sign16 (shr_ofNat and_mask mod_lt32)

set_option maxHeartbeats 16000000 in
theorem advance (s : State) (len g L d hp : Nat) (tree mask : BitVec 64) (z : BitVec 64)
    (hlg : len + g < 2^64) (hL : L + 1 < 2 ^ 32) (hd : d < 2 ^ 32) (hp64 : hp < 64)
    (hlf : (tree &&& mask).toNat < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x230224#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hxlen : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 len)
    (hxg : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 g)
    (hnext : ∀ sf : State, sf.pc = (if L + 1 = d then 0x2304c0#64 else 0x22fe8c#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (L+1) →
      sf.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (len+g) →
      sf.readReg64 (.gpr 27#5) = 1#64 → KeepRegsV KLayer s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((s.sp + 40#64) ↦₆₄ mask) ∗
         ((s.sp + 64#64) ↦₃₂ BitVec.ofNat 32 d) ∗ ((s.sp + 112#64) ↦₆₄ (tree >>> hp)) ∗
         ((s.sp + 120#64) ↦₆₄ (tree &&& mask)) ∗ ((s.sp + 104#64) ↦₃₂ BitVec.ofNat 32 (L + 1)) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 (len+g)) ∗
         ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (len+g)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((s.sp + 40#64) ↦₆₄ mask) ∗
       ((s.sp + 64#64) ↦₃₂ BitVec.ofNat 32 d) ∗ ((s.sp + 112#64) ↦₆₄ tree) ∗
       ((s.sp + 120#64) ↦₆₄ z) ∗ ((s.sp + 104#64) ↦₃₂ BitVec.ofNat 32 (L + 1)) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 len) ∗ F) post := by
  have hcode := sign32_hasCode
  have hsh : ((tree &&& mask) >>> 32 == 0#64) = true := by
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlf]; rfl
  have esh : tree >>> ((BitVec.ofNat 64 hp).toNat % 64) = tree >>> hp := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64), Nat.mod_eq_of_lt hp64]
  have e32 : BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 d)) = BitVec.ofNat 32 d := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ofNat]
    omega
  have e33 : BitVec.setWidth 32 (BitVec.ofNat 64 (L + 1)) = BitVec.ofNat 32 (L + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have ea : BitVec.ofNat 64 len + BitVec.ofNat 64 g = BitVec.ofNat 64 (len + g) := by
    rw [BitVec.ofNat_add]
  wp_sym_steps 9
  simp only [hsh, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ea]
  wp_sym_steps 7
  simp only [esh, e32, e33, show BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (L+1))) = BitVec.ofNat 32 (L+1) by simp]
  wp_sym_steps 1
  have hiff : (BitVec.ofNat 32 (L + 1) = BitVec.ofNat 32 d) ↔ L + 1 = d := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    · intro h; rw [h]
  have e64 : BitVec.zeroExtend 64 (BitVec.ofNat 32 (L + 1)) = BitVec.ofNat 64 (L + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ofNat]
    omega
  simp only [bne_iff_ne, ne_eq, hiff]
  by_cases hc : L + 1 = d
  · simp only [hc, not_true_eq_false, ite_false] at hnext ⊢
    wp_sym_steps 1
    refine hnext _ (by simp [wp_norm, hc]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
      (by simp [wp_norm, ← hc, e64]) (by simp [wp_norm]) (by simp [wp_norm])
      ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KLayer, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
  · simp only [hc, not_false_eq_true, ite_true]
    refine hnext _ (by simp [wp_norm, hc]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
      (by simp [wp_norm, e64]) (by simp [wp_norm]) (by simp [wp_norm])
      ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KLayer, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]


end Harness.Shake.Sign32
