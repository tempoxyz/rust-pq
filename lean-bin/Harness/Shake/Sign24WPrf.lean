/- WOTS+ secret-key derivation, at the same thash entry used by key generation. -/
import Harness.Shake.Sign24WHash
import Harness.Shake.Sign24FTree
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start24

namespace Harness.Shake.Sign24

arm64_proof_prelude

abbrev wsecret (seed sk : List (BitVec 8)) (tr : BitVec 64) (L leaf c : Nat) :=
  Xmss24.skC seed sk (BitVec.ofNat 32 L) tr (BitVec.ofNat 32 leaf) c

theorem wsecret_length (seed sk : List (BitVec 8)) (tr : BitVec 64) (L leaf c : Nat) :
    (wsecret seed sk tr L leaf c).length = 24 := Spec.shake256_length _ _

abbrev KWp : List (BitVec 5) := [19#5, 20#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem wprf (hth : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (tr w : BitVec 64) (L leaf c len : Nat) (hc : c < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d5cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hl : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 L)
    (hcr : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c)
    (hlen : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 len)
    (hnext : ∀ sf : State, sf.pc = 0x22d610#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → sf.readReg64 (.gpr 21#5) = tr → KeepRegsV KWp s sf →
      SepWP Harness.Text.textProg target sf
        (memRegion (s.sp + 648#64) 208 ∗ ((s.sp + 384#64) ↦ₛ wsecret seed sk tr L leaf c) ∗
         ((s.sp + 96#64) ↦₆₄ tr) ∗ ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗
         ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 len) ∗
         ((s.sp + 240#64) ↦ₛ seed) ∗ ((s.sp + 112#64) ↦ₛ sk) ∗
         Tables ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 648#64) 208 ∗ memRegion (s.sp + 384#64) 24 ∗
       ((s.sp + 96#64) ↦₆₄ tr) ∗ ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗
       ((s.sp + 88#64) ↦₆₄ w) ∗
       ((s.sp + 240#64) ↦ₛ seed) ∗ ((s.sp + 112#64) ↦ₛ sk) ∗
       Tables ∗ rc ∗ stackFrameAt s.sp 1008 ∗ F) post := by
  have hcode := sign24_hasCode
  rw [memRegion_split_le (s.sp + 648#64) 28 208 (by decide) (by decide), sepConj_assoc]
  refine Xmss16.sepWP_mem28 fun z0 z1 z2 z3 z4 z5 => ?_
  simp only [Xmss16.Cells, sepConj_assoc]
  wp_sym_steps 3
  have hne : (BitVec.ofNat 64 c == 4294967296#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  simp only [hne, Bool.false_eq_true, ite_false]
  wp_sym_steps 14
  refine sepWP_of_pre_eq ?_ (call_thash24' hth _ s.sp (by simp [wp_norm])
    (s.sp + 384#64) (s.sp + 240#64) (s.sp + 648#64) (s.sp + 112#64)
    seed hseed (BitVec.ofNat 32 L) tr 5#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) 0#32 sk hsk
    (memRegion (s.sp + 648#64 + BitVec.ofNat 64 28) (208-28) ∗
     ((s.sp + 96#64) ↦₆₄ tr) ∗ ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗
     ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 len) ∗ F)
    0x22d610#64 target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [← Xmss16.cells_at]
    simp only [Xmss16.Cells, tr32, sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
    first | frame_perm | (simp only [Tables]; frame_perm)
  intro sf pcf runf alf spf kf
  obtain ⟨c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,cfp,cv⟩ := kf
  simp only [wp_norm] at c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine SepWP.weaken_pre ?_ (hnext sf pcf runf alf spf c21 ⟨fun r hr => ?_,trivial,cv⟩)
  · rw [memRegion_split_le (s.sp + 648#64) 28 208 (by decide) (by decide)]
    sep_frame_apply entails_frame_left (Xmss16.at_mem (s.sp + 648#64) tr (BitVec.ofNat 32 L)
      5#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) 0#32)
    refine Entails.of_eq ?_
    simp only [wsecret, Xmss24.skC, Tables]
    frame_perm
  · simp only [KWp, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> first | assumption | exact cfp

end Harness.Shake.Sign24
