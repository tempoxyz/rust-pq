/-
`fors_pk_from_sig::<32>` between the digits and the tree loop (`0x22cb50` to `0x22cbf8`): the
`FORS_ROOTS` address, `start` on the `T` sponge, and the loop's frame cells.
-/
import Harness.Shake.Fpk32Frame
import Harness.Shake.Fpk16Mid
import Harness.Shake.Thash32
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start32

namespace Harness.Shake.Fpk32

arm64_proof_prelude

/-- The `T` sponge after `start` over the `FORS_ROOTS` address. -/
abbrev tStart (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) :
    Sponge.Lanes × Nat :=
  result seed layer tree 4#32 kp 0#32 0#32

/-- What the setup keeps. -/
def K_su (s0 s : State) : Prop :=
  (∀ r ∈ [21#5, 22#5, 23#5, 24#5], s.readReg64 (.gpr r) = s0.readReg64 (.gpr r)) ∧
    calleeSavedVRegs s = calleeSavedVRegs s0

theorem ub32 (a : Nat) (h : a < 2 ^ 32) :
    (BitVec.ofNat 64 a &&& 4294967295#64) <<< 5 + 32#64 = BitVec.ofNat 64 (32 * (a + 1)) := by
  have h1 : BitVec.ofNat 64 a &&& 4294967295#64 = BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (4294967295#64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    omega
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22cb50` to the first tree: the address, `start`, then `i = 0` and the path offset. -/
theorem setup (hs32 : subroutine_ok Harness.Text.textProg 0x227268#64 start32Spec)
    (s : State) (out ptr seedp adrsp cap len z16 z24 z32 z40 z48 z64 z88 : BitVec 64) (j344 : BitVec 32)
    (seed : List (BitVec 8)) (hseed : seed.length = 32)
    (layer typ kp w2 w3 : BitVec 32) (tree : BitVec 64) (a K : Nat)
    (ha24 : a < 24) (hK0 : 0 < K) (hK32 : K < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cb50#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = 4#64)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 K)
    (hx29 : s.readReg64 Reg.fp = out)
    (hnext : ∀ s' : State, s'.pc = 0x22cbf8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 19#5) = s.sp + 112#64 →
      s'.readReg64 (.gpr 28#5) = s.sp + 320#64 →
      s'.readReg64 (.gpr 26#5) = BitVec.setWidth 64 kp →
      s'.readReg64 (.gpr 27#5) = BitVec.setWidth 64 typ →
      s'.readReg64 Reg.fp = BitVec.setWidth 64 layer →
      K_su s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 16#64) ↦₆₄ out) ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 a) ∗
         ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (32 * (a + 1))) ∗
         ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((s.sp + 48#64) ↦₆₄ ptr) ∗
         ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (32 * (0 * (a + 1)) + 32)) ∗
         ((s.sp + 88#64) ↦₆₄ tree) ∗
         ((s.sp + 104#64) ↦₆₄ seedp) ∗ ((s.sp + 688#64) ↦₆₄ adrsp) ∗
         ((s.sp + 112#64) ↦₆₄* (tStart seed layer tree kp).1) ∗
         ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 (tStart seed layer tree kp).2) ∗
         Fpk16.AtF s.sp layer tree 4#32 kp 0#32 0#32 ∗
         At adrsp layer tree typ kp w2 w3 ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ z16) ∗ ((s.sp + 24#64) ↦₆₄ z24) ∗ ((s.sp + 32#64) ↦₆₄ z32) ∗
       ((s.sp + 40#64) ↦₆₄ z40) ∗ ((s.sp + 48#64) ↦₆₄ z48) ∗ ((s.sp + 64#64) ↦₆₄ z64) ∗
       ((s.sp + 88#64) ↦₆₄ z88) ∗
       ((s.sp + 104#64) ↦₆₄ seedp) ∗ ((s.sp + 688#64) ↦₆₄ adrsp) ∗
       memRegion (s.sp + 112#64) 208 ∗
       ((s.sp + 320#64) ↦₆₄ cap) ∗ ((s.sp + 328#64) ↦₆₄ ptr) ∗ ((s.sp + 336#64) ↦₆₄ len) ∗
       ((s.sp + 344#64) ↦₃₂ j344) ∗
       At adrsp layer tree typ kp w2 w3 ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := fpk32_hasCode
  simp only [At]
  rw [pointsTo64_split32 (adrsp + 8#64), lo_append, hi_append]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 1
  rw [pointsTo64_split32 (s.sp + 328#64), pointsTo64_split32 (s.sp + 336#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 21
  refine sepWP_of_pre_eq ?_ (Thash32.call_start hs32 _ (s.sp + 112#64) seedp (s.sp + 320#64) seed hseed
    layer tree 4#32 kp 0#32 0#32
    (((s.sp + 16#64) ↦₆₄ out) ∗ ((s.sp + 24#64) ↦₆₄ z24) ∗ ((s.sp + 32#64) ↦₆₄ z32) ∗
     ((s.sp + 40#64) ↦₆₄ z40) ∗ ((s.sp + 48#64) ↦₆₄ ptr) ∗ ((s.sp + 64#64) ↦₆₄ z64) ∗
     ((s.sp + 88#64) ↦₆₄ tree) ∗
     ((s.sp + 104#64) ↦₆₄ seedp) ∗ ((s.sp + 688#64) ↦₆₄ adrsp) ∗
     (adrsp ↦₆₄ tree) ∗ ((adrsp + 8#64) ↦₃₂ layer) ∗ ((adrsp + 12#64) ↦₃₂ typ) ∗
     ((adrsp + 16#64) ↦₃₂ kp) ∗ ((adrsp + 20#64) ↦₃₂ w2) ∗ ((adrsp + 24#64) ↦₃₂ w3) ∗ F)
    0x22cba8#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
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
    (by simp [wp_norm]) (by simp [wp_norm, c19, hspf]) (by simp [wp_norm, c28, hspf])
    (by simp [wp_norm, c26]) (by simp [wp_norm]) (by simp [wp_norm, cfp]) ?_)
  · simp only [wp_norm, -reduceStackFrameAt, hspf, At, Fpk16.AtF, BitVec.add_assoc, BitVec.reduceAdd]
    rw [pointsTo64_split32 (s.sp + 328#64), pointsTo64_split32 (adrsp + 8#64), ub32 a (by omega),
      w64_of32 a (by omega), add1]
    simp only [tStart, lo_append, hi_append, BitVec.add_assoc, BitVec.reduceAdd, Nat.zero_mul, Nat.zero_add]
    ac_rfl
  refine ⟨fun r hr => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h <;> subst h <;> simp [wp_norm, c21, c22, c23, c24, hx23, hx24]
  · simp [wp_norm, cv]

end Harness.Shake.Fpk32
