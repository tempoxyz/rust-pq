/- The signing path takes exactly the number of hash steps selected by the linked digit buffer. -/
import Harness.Shake.Sign32WPrf
import Harness.Shake.WDigBase
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

abbrev KWd : List (BitVec 5) := [19#5, 20#5, 22#5, 23#5, 24#5, 25#5, 26#5, 29#5]

abbrev wval (seed sk : List (BitVec 8)) (L leaf : Nat) (tr : BitVec 64) (c : Nat)
    (dv : BitVec 32) : List (BitVec 8) :=
  whChain seed tr L leaf c 0 dv.toNat (wsecret seed sk tr L leaf c)

theorem wval_length (seed sk : List (BitVec 8)) (L leaf : Nat) (tr : BitVec 64) (c : Nat)
    (dv : BitVec 32) : (wval seed sk L leaf tr c dv).length = 32 :=
  Wots32.chainH_length _ _ _ _ _ _ _ _ _ (wsecret_length _ _ _ _ _ _)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem wdigit (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 32)
    (tr dp : BitVec 64) (L leaf c : Nat) (hc : c < 2 ^ 32) (dv : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ff0c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = s.sp + 512#64)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 448#64)
    (h21 : s.readReg64 (.gpr 21#5) = tr)
    (h22 : s.readReg64 (.gpr 22#5) = s.sp + 928#64)
    (hcp : s.readReg64 (.gpr 25#5) = s.sp + 720#64)
    (hl : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 L)
    (hcr : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 c)
    (hnext : ∀ sf : State, sf.pc = 0x23006c#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegsV KWd s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 96#64) ↦₆₄ dp) ∗ ((dp + BitVec.ofNat 64 (4 * c)) ↦₃₂ dv) ∗
         WHMem s.sp seed tr leaf (wval seed sk L leaf tr c dv) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 96#64) ↦₆₄ dp) ∗ ((dp + BitVec.ofNat 64 (4 * c)) ↦₃₂ dv) ∗
       WHMem s.sp seed tr leaf (wsecret seed sk tr L leaf c) ∗ F) post := by
  have hcode := sign32_hasCode
  rw [← WDig.shl2 c (by omega)]
  wp_sym_steps 3
  have hz : BitVec.setWidth 64 dv = 0#64 ↔ dv.toNat = 0 := by
    have := dv.isLt
    simp only [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hdg := dv.isLt
  have ext : BitVec.setWidth 64 dv = BitVec.ofNat 64 dv.toNat := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  cases dg : dv.toNat with
  | zero =>
    refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm, hz, dg]) (by simp [wp_norm, hrun])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal)
      (by simp [wp_norm]) ⟨fun r hr => ?_, trivial, ?_⟩)
    · simp only [wval, whChain, dg, Wots32.chainH, WDig.shl2 c (by omega)]
    · simp only [KWd, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
  | succ m =>
    have hne : (BitVec.zeroExtend 64 dv == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zeroExtend_eq_setWidth, hz]; omega
    simp only [hne, Bool.false_eq_true, ite_false]
    wp_sym_steps 2
    refine sepWP_of_pre_eq ?_ (hashLoop hmc hs seed hseed tr L leaf c (m+1) (by omega)
      (((s.sp + 96#64) ↦₆₄ dp) ∗ ((dp + BitVec.ofNat 64 (4 * c)) ↦₃₂ dv) ∗ F)
      target post m _ 0 _ (wsecret_length seed sk tr L leaf c) (by omega)
      (by simp [wp_norm]) (by simp [wp_norm, hrun]) (by unfold State.spAligned at *; simpa [wp_norm] using hal)
      ?_ (by simp [wp_norm, h21]) (by simp [wp_norm]) ?_)
    · simp only [wp_norm, WDig.shl2 c (by omega)]; frame_perm
    · simp [WHRegs, wp_norm, h19,h20,h22,hcp,hl,hcr,ext,dg]
    intro sf pcf runf alf spf _ kf
    simp only [wp_norm] at spf
    refine sepWP_of_pre_eq ?_ (hnext sf pcf runf alf spf ⟨fun r hr => ?_,trivial,?_⟩)
    · simp only [wp_norm, wval, dg]; frame_perm
    · rw [kf.1 r ((show ∀ x ∈ KWd, x ∈ KMv by decide) r hr)]
      simp only [KWd, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simpa only [wp_norm] using kf.2.2

end Harness.Shake.Sign32
