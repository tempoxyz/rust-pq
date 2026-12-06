/-
`slh_verify_internal::<32>` (`0x22e080`): the prologue and the signature-length check.
-/
import Harness.Shake.Vfy32Code
import Harness.Shake.VfyGen
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Xmss16 Harness.Sponge.Finish
  Harness.Shake.VfyGen
open Harness.Shake.Vfy16 (Prm bneN z32)

namespace Harness.Shake.Vfy32

arm64_proof_prelude

theorem saved272 (sp x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64) :
    Saved (sp + 272#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 =
      (((sp + 176#64) ↦₆₄ x29) ∗ ((sp + 184#64) ↦₆₄ x30) ∗ ((sp + 192#64) ↦₆₄ x28) ∗
       ((sp + 200#64) ↦₆₄ x27) ∗ ((sp + 208#64) ↦₆₄ x26) ∗ ((sp + 216#64) ↦₆₄ x25) ∗
       ((sp + 224#64) ↦₆₄ x24) ∗ ((sp + 232#64) ↦₆₄ x23) ∗ ((sp + 240#64) ↦₆₄ x22) ∗
       ((sp + 248#64) ↦₆₄ x21) ∗ ((sp + 256#64) ↦₆₄ x20) ∗ ((sp + 264#64) ↦₆₄ x19)) := by
  simp only [Saved, sepConj_assoc]
  rw [show sp + 272#64 - 96#64 = sp + 176#64 from by bv_omega,
    show sp + 272#64 - 88#64 = sp + 184#64 from by bv_omega,
    show sp + 272#64 - 80#64 = sp + 192#64 from by bv_omega,
    show sp + 272#64 - 72#64 = sp + 200#64 from by bv_omega,
    show sp + 272#64 - 64#64 = sp + 208#64 from by bv_omega,
    show sp + 272#64 - 56#64 = sp + 216#64 from by bv_omega,
    show sp + 272#64 - 48#64 = sp + 224#64 from by bv_omega,
    show sp + 272#64 - 40#64 = sp + 232#64 from by bv_omega,
    show sp + 272#64 - 32#64 = sp + 240#64 from by bv_omega,
    show sp + 272#64 - 24#64 = sp + 248#64 from by bv_omega,
    show sp + 272#64 - 16#64 = sp + 256#64 from by bv_omega,
    show sp + 272#64 - 8#64 = sp + 264#64 from by bv_omega]

set_option maxHeartbeats 16000000 in
theorem vchk (s : State) (P : BitVec 64) (n m h d hp a k siglen : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64)
    (hn : n = 32) (hd : d < 2 ^ 32) (hhp : hp < 2 ^ 20) (ha : a < 2 ^ 8) (hk : k * (a + 1) < 2 ^ 32)
    (hsl : siglen < 2 ^ 64) (hd' : d * ((hp + 67) * 32) < 2 ^ 40)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e080#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = P) (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 siglen)
    (hnext : ∀ s' : State,
      s'.pc = (if siglen = 32 + 32 * (k * (a + 1)) + d * ((hp + 67) * 32) then 0x22e0cc#64
        else 0x22e430#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp - 272#64 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a → s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 k →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d → s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (32 * (k * (a + 1))) →
      s'.readReg64 (.gpr 20#5) = BitVec.ofNat 64 ((hp + 67) * 32) →
      s'.readReg64 (.gpr 0#5) = P → s'.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      s'.readReg64 (.gpr 3#5) = BitVec.ofNat 64 siglen →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5))
          (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5))
          (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗
         Prm P n m h d hp a k ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 96#64) ↦₆₄ w0) ∗ ((s.sp - 88#64) ↦₆₄ w1) ∗ ((s.sp - 80#64) ↦₆₄ w2) ∗
       ((s.sp - 72#64) ↦₆₄ w3) ∗ ((s.sp - 64#64) ↦₆₄ w4) ∗ ((s.sp - 56#64) ↦₆₄ w5) ∗
       ((s.sp - 48#64) ↦₆₄ w6) ∗ ((s.sp - 40#64) ↦₆₄ w7) ∗ ((s.sp - 32#64) ↦₆₄ w8) ∗
       ((s.sp - 24#64) ↦₆₄ w9) ∗ ((s.sp - 16#64) ↦₆₄ w10) ∗ ((s.sp - 8#64) ↦₆₄ w11) ∗
       Prm P n m h d hp a k ∗ F) post := by
  have hcode := vfy32_hasCode
  subst hn
  simp only [Prm]
  wp_sym_steps 19
  have hX := xBn hp 67 32 hhp (by decide) (by decide)
  have hY := forsBn 32 k a (by omega) hk (by decide)
  have hk32 : k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos a)) hk
  have hD : (hp + 67) * 32 * d < 2 ^ 64 := by rw [Nat.mul_comm]; omega
  have hS := sumN 32 (32 * (k * (a + 1))) ((hp + 67) * 32) d hD
  simp only [z32 a (by omega), z32 k hk32, z32 d hd, hX, hY, hS]
  rw [bneN siglen _ hsl (by omega)]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm, z32 hp (by omega)]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hx0])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hx3]) (by simp [wp_norm]))
  · simp only [wp_norm, Saved, sepConj_assoc]
  · simp [wp_norm]

end Harness.Shake.Vfy32
