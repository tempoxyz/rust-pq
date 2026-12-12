import Harness.Shake.Sign32Code
import Harness.Shake.Xpk32Load
import Harness.Shake.Xpk24Load
import Harness.Shake.Params16
open Arm64 ProofLib KeccakBin KeccakBin.Round

namespace Harness.Shake.Sign32

arm64_proof_prelude

abbrev KH29 : List (BitVec 5) := [19#5, 20#5, 21#5, 25#5, 23#5, 24#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 64000000 in
theorem hpk29 (s : State) (P : BitVec 64) (n m h d hp a k : Nat) (z0 z1 z2 z3 z4 z5 z6 : BitVec 64)
    (o : BitVec 32) (pk : List (BitVec 8)) (hpk : pk.length = 32) (hd0 : 0 < d) (hd : d < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22fb34#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 312#64)
    (hnext : ∀ s' : State, s'.pc = 0x22fe50#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 26#5) = 1#64 → s'.readReg64 (.gpr 22#5) = 0#64 →
      KeepRegsV KH29 s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 312#64) ↦ₛ pk) ∗ ((s.sp + 344#64) ↦₆₄ 0#64) ∗ ((s.sp + 352#64) ↦₆₄ 1#64) ∗
         ((s.sp + 360#64) ↦₆₄ 0#64) ∗ ((s.sp + 368#64) ↦ₛ pk) ∗ ((s.sp + 88#64) ↦₆₄ P) ∗
         Vfy16.PrmR P n m h d hp a k ∗ ((s.sp + 64#64) ↦₃₂ BitVec.ofNat 32 d) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 312#64) ↦ₛ pk) ∗
       ((s.sp + 344#64) ↦₆₄ z0) ∗ ((s.sp + 352#64) ↦₆₄ z1) ∗ ((s.sp + 360#64) ↦₆₄ z2) ∗
       ((s.sp + 368#64) ↦₆₄ z3) ∗ ((s.sp + 376#64) ↦₆₄ z4) ∗ ((s.sp + 384#64) ↦₆₄ z5) ∗ ((s.sp + 392#64) ↦₆₄ z6) ∗ ((s.sp + 88#64) ↦₆₄ P) ∗
       Vfy16.PrmR P n m h d hp a k ∗ ((s.sp + 64#64) ↦₃₂ o) ∗ F) post := by
  have hcode := sign32_hasCode
  match pk, hpk with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31], _ =>
  simp only [Vfy16.PrmR] at hnext ⊢
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd] at hnext ⊢
  wp_sym_steps 82
  have hz : ¬(BitVec.zeroExtend 64 (BitVec.ofNat 32 d) == 0#64) = true := by
    simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_ofNat]; omega
  simp only [hz]
  have e := Xpk32.quad_bytes (s.sp + 368#64) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
  simp only [Xpk16.pk8, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd] at e
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ⟨fun r hr => ?_, trivial, ?_⟩)
  · rw [← e]; simp only [sepConj_assoc, Xpk24.sw32_8, Xpk24.sw64_8]
  · simp only [KH29, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]


end Harness.Shake.Sign32
