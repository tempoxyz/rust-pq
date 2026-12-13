import Harness.Sha2.Vfy16Code
import Harness.Shake.Vfy16Blk
import Harness.Shake.Params16
import Harness.Sha2.SchedLoop
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs
arm64_proof_prelude

open Harness.Shake.Vfy16 (KA2 KB ult_false cinc_div8 lsl_lsr neg_sh ForsTyp mask_eq typ_eq subN addN w32_of w64_of32)
set_option proofLib.wpAutoFocusInSteps true in
set_option maxHeartbeats 16000000 in
theorem vdigA (s : State) (P dp : BitVec 64) (m h hp a k : Nat)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha : a < 2 ^ 32) (hk : k < 2 ^ 32)
    (htb : 0 < (h - hp + 7) / 8) (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 ≤ m) (hm64 : m < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233614#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx25 : s.readReg64 (.gpr 25#5) = P) (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hnext : ∀ s' : State, s'.pc = 0x233654#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 16#5) = dp →
      s'.readReg64 (.gpr 15#5) = BitVec.ofNat 64 ((a * k + 7) / 8) →
      s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (h - hp) →
      s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (Spec.toInt (([] : List (BitVec 8))) % 2 ^ 64) →
      s'.readReg64 (.gpr 10#5) = BitVec.ofNat 64 ((a * k + 7) / 8 + (h - hp + 7) / 8) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 m →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 ((h - hp + 7) / 8) →
      s'.readReg64 (.gpr 13#5) = dp + BitVec.ofNat 64 ((a * k + 7) / 8 + 0) →
      KeepRegsV KA2 s s' →
      SepWP Harness.Text.textProg target s'
        (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗ ((s.sp + 128#64) ↦₆₄ dp) ∗
         ((s.sp + 136#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 h) ∗ ((s.sp + 128#64) ↦₆₄ dp) ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) post := by
  have hcode := vfy16_hasCode
  wp_sym_steps 12
  have hAK : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 a)) *
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k)) = BitVec.ofNat 64 (a * k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk]
  have hD : BitVec.zeroExtend 64 (BitVec.ofNat 32 h - BitVec.truncate 32 (BitVec.ofNat 64 hp)) =
      BitVec.ofNat 64 (h - hp) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64), Nat.mod_eq_of_lt (by omega : hp < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : h < 2 ^ 32)]; omega
  have hTB : BitVec.ofNat 64 (h - hp + 7) >>> 3 = BitVec.ofNat 64 ((h - hp + 7) / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  simp only [hAK, hD, hTB, cinc_div8 (a * k) (by omega), addN]
  rw [show (h - hp + 7) / 8 + (a * k + 7) / 8 = (a * k + 7) / 8 + (h - hp + 7) / 8 by omega]
  rw [ult_false m ((a * k + 7) / 8 + (h - hp + 7) / 8) hm64 (by omega) hm]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm, Spec.toInt]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KA2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
theorem vdigB (s : State) (dp : BitVec 64) (m mtb hp md : Nat) (z80 z88 z32 z40 : BitVec 64)
    (hhp : hp + 7 < 2 ^ 32) (hlb : 0 < (hp + 7) / 8) (hmt : mtb < 2 ^ 32)
    (hm : mtb + (hp + 7) / 8 ≤ m) (hm64 : m < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233664#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx10 : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 mtb)
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 m)
    (hx16 : s.readReg64 (.gpr 16#5) = dp)
    (x15 : s.readReg64 (.gpr 15#5) = BitVec.ofNat 64 md)
    (hnext : ∀ s' : State, s'.pc = 0x23368c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 10#5) = dp + BitVec.ofNat 64 (mtb + 0) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (Spec.toInt (([] : List (BitVec 8))) % 2 ^ 64) →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 ((hp + 7) / 8) →
      KeepRegsV KB s s' →
      SepWP Harness.Text.textProg target s' (((s.sp + 80#64) ↦₆₄ dp) ∗
       ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 md) ∗
       ((s.sp + 32#64) ↦₆₄ s.readReg64 (.gpr 26#5)) ∗
       ((s.sp + 40#64) ↦₆₄ s.readReg64 (.gpr 24#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s (((s.sp + 80#64) ↦₆₄ z80) ∗
       ((s.sp + 88#64) ↦₆₄ z88) ∗
       ((s.sp + 32#64) ↦₆₄ z32) ∗
       ((s.sp + 40#64) ↦₆₄ z40) ∗ F) post := by
  have hcode := vfy16_hasCode
  wp_sym_steps 5
  have hL : BitVec.ofNat 64 (hp + 7) >>> 3 = BitVec.ofNat 64 ((hp + 7) / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  simp only [hL, addN]
  rw [ult_false m (mtb + (hp + 7) / 8) hm64 (by omega) hm]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 5
  refine Harness.Sha2.Sched.pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm, Spec.toInt]) (by simp [wp_norm]) ?_)
  · try frame_perm
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KB, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst h <;> simp [wp_norm]
  · simp [wp_norm]


end Harness.Sha2.Vfy16
