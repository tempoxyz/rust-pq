/-
`fors_pk_from_sig::<16>` between the digits and the tree loop (`0x228abc` to `0x228b54`): the
`FORS_ROOTS` address, `start` on the `T` sponge, and the loop's frame cells.
-/
import Harness.Shake.Fpk16Fin
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start16

namespace Harness.Shake.Fpk16

arm64_proof_prelude

/-- The `T` sponge after `start` over the `FORS_ROOTS` address. -/
abbrev tStart (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) :
    Sponge.Lanes × Nat :=
  result seed layer tree 4#32 kp 0#32 0#32

/-- What the setup keeps: it loads the key pair word into `x29`. -/
def K_su (s0 s : State) : Prop :=
  (∀ r ∈ [21#5, 22#5, 23#5, 24#5, 28#5], s.readReg64 (.gpr r) = s0.readReg64 (.gpr r)) ∧
    calleeSavedVRegs s = calleeSavedVRegs s0

theorem ub_val (a : Nat) (h : a < 2 ^ 32) :
    (BitVec.ofNat 64 a &&& 4294967295#64) <<< 4 + 16#64 = BitVec.ofNat 64 (16 * (a + 1)) := by
  have h1 : BitVec.ofNat 64 a &&& 4294967295#64 = BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show 4294967295 % 2 ^ 64 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [h1, shl4_val a (by omega)]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem ze_of (x : Nat) (h : x < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := w64_of32 x h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x228abc` to the first tree: the address, `start`, then `i = 0` and the path offset. -/
theorem setup (h16 : subroutine_ok Harness.Text.textProg 0x2254fc#64 start16Spec)
    (s : State) (out ptr seedp adrsp cap len z8 z16 z24 z32 z40 z56 : BitVec 64) (j344 : BitVec 32)
    (seed : List (BitVec 8)) (hseed : seed.length = 16)
    (layer typ kp w2 w3 : BitVec 32) (tree : BitVec 64) (a K : Nat)
    (ha24 : a < 24) (hK0 : 0 < K) (hK32 : K < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228abc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = 4#64)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 K)
    (hx29 : s.readReg64 (.gpr 29#5) = out)
    (hnext : ∀ s' : State, s'.pc = 0x228b54#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 19#5) = s.sp + 112#64 →
      s'.readReg64 (.gpr 20#5) = adrsp →
      s'.readReg64 (.gpr 25#5) = tree →
      s'.readReg64 (.gpr 26#5) = BitVec.setWidth 64 layer →
      s'.readReg64 (.gpr 27#5) = BitVec.setWidth 64 typ →
      s'.readReg64 (.gpr 29#5) = BitVec.setWidth 64 kp →
      K_su s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 8#64) ↦₆₄ out) ∗ ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 a) ∗
         ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (16 * (a + 1))) ∗
         ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((s.sp + 40#64) ↦₆₄ ptr) ∗
         ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (16 * (0 * (a + 1)) + 16)) ∗
         ((s.sp + 88#64) ↦₆₄ seedp) ∗ ((s.sp + 656#64) ↦₆₄ adrsp) ∗
         ((s.sp + 112#64) ↦₆₄* (tStart seed layer tree kp).1) ∗
         ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 (tStart seed layer tree kp).2) ∗
         AtF s.sp layer tree 4#32 kp 0#32 0#32 ∗
         At adrsp layer tree typ kp w2 w3 ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 8#64) ↦₆₄ z8) ∗ ((s.sp + 16#64) ↦₆₄ z16) ∗ ((s.sp + 24#64) ↦₆₄ z24) ∗
       ((s.sp + 32#64) ↦₆₄ z32) ∗ ((s.sp + 40#64) ↦₆₄ z40) ∗ ((s.sp + 56#64) ↦₆₄ z56) ∗
       ((s.sp + 88#64) ↦₆₄ seedp) ∗ ((s.sp + 656#64) ↦₆₄ adrsp) ∗
       memRegion (s.sp + 112#64) 208 ∗
       ((s.sp + 320#64) ↦₆₄ cap) ∗ ((s.sp + 328#64) ↦₆₄ ptr) ∗ ((s.sp + 336#64) ↦₆₄ len) ∗
       ((s.sp + 344#64) ↦₃₂ j344) ∗
       At adrsp layer tree typ kp w2 w3 ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := fpk16_hasCode
  simp only [At]
  rw [pointsTo64_split32 (adrsp + 8#64), lo_append, hi_append]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 1
  rw [pointsTo64_split32 (s.sp + 328#64), pointsTo64_split32 (s.sp + 336#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 17
  refine sepWP_of_pre_eq ?_ (Thash16.call_start16 h16 _ (s.sp + 112#64) seedp (s.sp + 320#64) seed hseed
    layer tree 4#32 kp 0#32 0#32
    (((s.sp + 8#64) ↦₆₄ out) ∗ ((s.sp + 16#64) ↦₆₄ z16) ∗ ((s.sp + 24#64) ↦₆₄ z24) ∗
     ((s.sp + 32#64) ↦₆₄ z32) ∗ ((s.sp + 40#64) ↦₆₄ ptr) ∗ ((s.sp + 56#64) ↦₆₄ z56) ∗
     ((s.sp + 88#64) ↦₆₄ seedp) ∗ ((s.sp + 656#64) ↦₆₄ adrsp) ∗
     (adrsp ↦₆₄ tree) ∗ ((adrsp + 8#64) ↦₃₂ layer) ∗ ((adrsp + 12#64) ↦₃₂ typ) ∗
     ((adrsp + 16#64) ↦₃₂ kp) ∗ ((adrsp + 20#64) ↦₃₂ w2) ∗ ((adrsp + 24#64) ↦₃₂ w3) ∗ F)
    0x228b04#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, At, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pointsTo64_split32 (s.sp + 328#64), lo_append, hi_append]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [hx23] at c23
  rw [hx24] at c24
  have hK1 : BitVec.setWidth 32 (BitVec.ofNat 64 K) = BitVec.ofNat 32 K := w32_of K hK32
  have hK2 : (BitVec.zeroExtend 64 (BitVec.ofNat 32 K) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]; omega
  have hK3 : (BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 K)) == 0#64) = false := by
    rw [hK1]; exact hK2
  have ha1 : BitVec.setWidth 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := w32_of a (by omega)
  wp_sym_steps 12
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrunf])
    (by unfold State.spAligned at *; simpa [wp_norm] using half) (by simp [wp_norm, hspf])
    (by simp [wp_norm]) (by simp [wp_norm, c19, hspf]) (by simp [wp_norm, c20])
    (by simp [wp_norm, c25]) (by simp [wp_norm, c26]) (by simp [wp_norm]) (by simp [wp_norm, cfp]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, hspf, At, AtF, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pointsTo64_split32 (s.sp + 328#64), pointsTo64_split32 (adrsp + 8#64), w64_of32 a (by omega),
      ub_val a (by omega), add1]
    simp only [lo_append, hi_append, BitVec.add_assoc, BitVec.reduceAdd, Nat.zero_mul, Nat.zero_add]
    ac_rfl
  refine ⟨fun r hr => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm, c21, c22, c23, c24, c28, hx23, hx24]
  · simp [wp_norm, cv]

end Harness.Shake.Fpk16
