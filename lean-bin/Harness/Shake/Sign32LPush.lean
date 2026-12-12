/- Copy the next root and append this layer to the hypertree signature, including allocation. -/
import Harness.Shake.Sign32Recover
import Harness.Shake.Sign16Layer
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.Sign16 (VJ VJg vj_room vj_put vjg_put vjg_grow vjg_full ult_nat)

abbrev KLP : List (BitVec 5) := [19#5, 20#5, 22#5, 23#5, 24#5, 25#5, 28#5]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 32000000 in
theorem lpushJ (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s : State)
    (ptr : BitVec 64) (cap off g : Nat) (data sig : List (BitVec 8)) (hsg : sig.length = g)
    (hg8 : 8 < g) (hv : VJg g cap data.length)
    (hfit : off + 2 * (data.length + g) ≤ 0x1000000) (sigp r0 r1 r2 r3 q0 q1 q2 q3 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2301dc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx26 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 g)
    (hx27 : s.readReg64 (.gpr 28#5) = sigp)
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat) (J : SepProp),
      VJg g cap' (data.length + g) → off ≤ off' → off' ≤ off + 2 * (data.length + g) →
      s'.pc = 0x230224#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 data.length →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 g → KeepRegsV KLP s s' →
      SepWP Harness.Text.textProg target s'
        (VJ (s.sp + 344#64) cap' ptr' (data ++ sig) ∗ HeapAt off' ∗ J ∗
         ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 24#64) ↦₆₄ ptr') ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ (sigp ↦ₛ sig) ∗
         ((s.sp + 368#64) ↦₆₄ r0) ∗ ((s.sp + 376#64) ↦₆₄ r1) ∗ ((s.sp + 384#64) ↦₆₄ r2) ∗ ((s.sp + 392#64) ↦₆₄ r3) ∗
         ((s.sp + 720#64) ↦₆₄ r0) ∗ ((s.sp + 728#64) ↦₆₄ r1) ∗ ((s.sp + 736#64) ↦₆₄ r2) ∗ ((s.sp + 744#64) ↦₆₄ r3) ∗
         stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VJ (s.sp + 344#64) cap ptr data ∗ HeapAt off ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 24#64) ↦₆₄ ptr) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ (sigp ↦ₛ sig) ∗
       ((s.sp + 368#64) ↦₆₄ q0) ∗ ((s.sp + 376#64) ↦₆₄ q1) ∗ ((s.sp + 384#64) ↦₆₄ q2) ∗ ((s.sp + 392#64) ↦₆₄ q3) ∗
       ((s.sp + 720#64) ↦₆₄ r0) ∗ ((s.sp + 728#64) ↦₆₄ r1) ∗ ((s.sp + 736#64) ↦₆₄ r2) ∗ ((s.sp + 744#64) ↦₆₄ r3) ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  have hcode := sign32_hasCode
  have hv' := hv
  obtain ⟨h1, h2, h3, h4⟩ := hv'
  have hsub := sub_ofNat' cap data.length h1 (by omega)
  have hz : (BitVec.ofNat 64 g == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    simp; omega
  by_cases hroom : data.length + g ≤ cap
  · rw [vj_room _ _ _ _ _ hroom (by omega)]
    simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 11
    rw [ult_nat _ _ (by omega) (by omega)]
    simp only [show ¬ cap - data.length < g by omega, decide_false, Bool.false_eq_true, ite_false]
    wp_sym_steps 2
    try simp only [hz, Bool.false_eq_true, ite_false]
    wp_sym_steps 5
    refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (ptr + BitVec.ofNat 64 data.length)
      sigp sig (by omega)
      (((s.sp + 344#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 352#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗
       memRegion (ptr + BitVec.ofNat 64 (data.length + g)) (cap - (data.length + g)) ∗
       HeapAt off ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 24#64) ↦₆₄ ptr) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       ((s.sp + 368#64) ↦₆₄ r0) ∗ ((s.sp + 376#64) ↦₆₄ r1) ∗ ((s.sp + 384#64) ↦₆₄ r2) ∗ ((s.sp + 392#64) ↦₆₄ r3) ∗
       ((s.sp + 720#64) ↦₆₄ r0) ∗ ((s.sp + 728#64) ↦₆₄ r1) ∗ ((s.sp + 736#64) ↦₆₄ r2) ∗ ((s.sp + 744#64) ↦₆₄ r3) ∗ stackFrameAt s.sp 112 ∗ F)
      0x230224#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [hsg, wp_norm, HeapAt]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hx27]
    · simp [wp_norm, hsg, hx26]
    intro sf hpcf hrunf half hspf hcs _
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
    simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    refine sepWP_of_pre_eq ?_ (hnext sf cap ptr off emp (vjg_put _ _ _ hv hroom) (Nat.le_refl _)
      (by omega) hpcf hrunf half hspf (by simp [wp_norm, cfp]) (by simp [c27, hx26]) ?_)
    · rw [emp_sepConj, ← sepConj_assoc, ← vj_put _ _ _ _ _ _ hsg]
      simp only [wp_norm, HeapAt, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; ac_rfl
    · refine ⟨fun r hr => ?_, trivial, ?_⟩
      · simp only [KLP, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h <;> subst h <;>
          simp [wp_norm, c19, c20, c21, c22, c23, c24, c25, c27, c28, cfp]
      · simp [wp_norm, cv]
  · have hfull := vjg_full _ _ _ hv (by omega)
    obtain ⟨hv2, hroom2, hbig⟩ := vjg_grow g cap hg8 (hfull ▸ hv)
    have hfit' : off + rnc1 cap g cap ≤ 0x1000000 := by omega
    unfold VJ
    rw [hfull, Nat.sub_self, memRegion_zero, sepConj_emp]
    simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 11
    have hult0 : (0#64).ult (BitVec.ofNat 64 g) = true := by
      rw [show (0#64) = BitVec.ofNat 64 0 from rfl, ult_nat _ _ (by omega) (by omega)]
      simp; omega
    simp only [BitVec.sub_self, hult0, ite_true]
    wp_sym_steps 6
    refine sepWP_of_pre_eq ?_ (call_dr1 hdr _ (s.sp + 344#64) ptr cap cap g off data hfull
      (by omega) (by omega) (by omega) hfit'
      (((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 24#64) ↦₆₄ ptr) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       (sigp ↦ₛ sig) ∗ ((s.sp + 368#64) ↦₆₄ r0) ∗ ((s.sp + 376#64) ↦₆₄ r1) ∗ ((s.sp + 384#64) ↦₆₄ r2) ∗ ((s.sp + 392#64) ↦₆₄ r3) ∗
       ((s.sp + 720#64) ↦₆₄ r0) ∗ ((s.sp + 728#64) ↦₆₄ r1) ∗ ((s.sp + 736#64) ↦₆₄ r2) ∗ ((s.sp + 744#64) ↦₆₄ r3) ∗ F)
      0x230284#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [wp_norm, HeapAt, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hfull]
    · simp [wp_norm, hx26]
    · simp [wp_norm]
    · simp [wp_norm]
    intro sf hpcf hrunf half hspf hcs
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
    simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    rw [← hspf]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_sym_steps 8
    have hc62 : rnc1 cap g cap < 2 ^ 62 := by omega
    have hsplit := memRegion_split' (b := newPtr1 off + BitVec.ofNat 64 cap) (n := g)
      (k := rnc1 cap g cap - (cap + g)) (b' := newPtr1 off + BitVec.ofNat 64 (cap + g))
      (N := rnc1 cap g cap - cap) (by omega)
      (by simp only [newPtr1, BitVec.ofNat_add, BitVec.add_assoc]) (by omega)
    simp only [wp_norm, newPtr1, BitVec.add_assoc, BitVec.reduceAdd] at hsplit
    refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ (newPtr1 off + BitVec.ofNat 64 cap)
      sigp sig (by omega)
      (((s.sp + 344#64) ↦₆₄ BitVec.ofNat 64 (rnc1 cap g cap)) ∗
       ((s.sp + 352#64) ↦₆₄ newPtr1 off) ∗ (newPtr1 off ↦ₛ data) ∗
       memRegion (newPtr1 off + BitVec.ofNat 64 (cap + g)) (rnc1 cap g cap - (cap + g)) ∗
       HeapAt (off + rnc1 cap g cap) ∗
       ((ptr ↦ₛ data) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (off - off)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 24#64) ↦₆₄ newPtr1 off) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 368#64) ↦₆₄ r0) ∗ ((s.sp + 376#64) ↦₆₄ r1) ∗ ((s.sp + 384#64) ↦₆₄ r2) ∗ ((s.sp + 392#64) ↦₆₄ r3) ∗
       ((s.sp + 720#64) ↦₆₄ r0) ∗ ((s.sp + 728#64) ↦₆₄ r1) ∗ ((s.sp + 736#64) ↦₆₄ r2) ∗ ((s.sp + 744#64) ↦₆₄ r3) ∗ stackFrameAt s.sp 112 ∗ F)
      0x230224#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [wp_norm, hspf, hsg, HeapAt, newPtr1, BitVec.add_assoc, BitVec.reduceAdd, hsplit]
      ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrunf]
    · unfold State.spAligned at *; simpa [wp_norm] using half
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hx27, c28]
    · simp [wp_norm, hsg, hx26, c27]
    intro sf2 hpc2 hrun2 hal2 hsp2 hcs2 _
    obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
    simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
    have hv2' : VJg g (rnc1 cap g cap) (data.length + g) := by rw [hfull]; exact hv2
    refine sepWP_of_pre_eq ?_ (hnext sf2 (rnc1 cap g cap) (newPtr1 off) (off + rnc1 cap g cap)
      ((ptr ↦ₛ data) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (off - off)) hv2' (by omega) (by omega) hpc2 hrun2 hal2
      (by rw [hsp2, hspf]) (by simp [wp_norm, dfp, hfull]) (by simp [d27, c27, hx26]) ?_)
    · rw [← sepConj_assoc, ← vj_put _ _ _ _ _ _ hsg]
      simp only [wp_norm, HeapAt, hfull, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
      ac_rfl
    · refine ⟨fun r hr => ?_, trivial, ?_⟩
      · simp only [KLP, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h <;> subst h <;>
          simp [wp_norm, c19, c20, c21, c22, c23, c24, c25, c27, c28, cfp, d19, d20, d21, d22, d23, d24,
            d25, d27, d28, dfp]
      · simp [wp_norm, cv, dv]


end Harness.Shake.Sign32
