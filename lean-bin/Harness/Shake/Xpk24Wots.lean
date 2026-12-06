/-
`xmss_pk_from_sig::<24>`'s chain loop: `fchain` runs the chain step from hash index `j` up to 14
on the value at `sp + 312`.
-/
import Harness.Shake.Xpk24Chain
import Harness.Shake.Xmss24Wots
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start24 Harness.Shake.Xmss24

namespace Harness.Shake.Xpk24

arm64_proof_prelude

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem fchain (hmc : MemcpyOk) (hs24 : subroutine_ok Harness.Text.textProg 0x22650c#64 start24Spec)
    (seed : List (BitVec 8)) (hseed : seed.length = 24)
    (layer : BitVec 32) (tree : BitVec 64) (i c : BitVec 32) (n : Nat) :
    ∀ (s : State) (m : List (BitVec 8)) (j : Nat)
    (al : BitVec 32) (at' : BitVec 64) (ty ak aw2 aw3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    m.length = 24 → j + n + 1 = 15 →
    s.pc = 0x22b104#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 23#5) = s.sp + 392#64 → s.readReg64 (.gpr 25#5) = s.sp + 312#64 →
    s.readReg64 (.gpr 28#5) = s.sp + 600#64 → s.readReg64 Reg.fp = s.sp + 808#64 →
    (s.readReg64 (.gpr 20#5)).truncate 32 = layer →
    (s.readReg64 (.gpr 24#5)).truncate 32 = i → (s.readReg64 (.gpr 22#5)).truncate 32 = c →
    s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j →
    (∀ s' : State, s'.pc = 0x22b068#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs KS s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 312#64) ↦ₛ chainH seed layer tree i c j (n + 1) m) ∗
         At (s.sp + 360#64) layer tree 0#32 i c 14#32 ∗ ((s.sp + 72#64) ↦₆₄ tree) ∗
         memRegion (s.sp + 392#64) 208 ∗ memRegion (s.sp + 600#64) 208 ∗
         memRegion (s.sp + 808#64) 24 ∗ (s.readReg64 (.gpr 21#5) ↦ₛ seed) ∗ Tables ∗
         rc ∗ stackFrameAt s.sp 512 ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 312#64) ↦ₛ m) ∗ At (s.sp + 360#64) al at' ty ak aw2 aw3 ∗
       ((s.sp + 72#64) ↦₆₄ tree) ∗ memRegion (s.sp + 392#64) 208 ∗ memRegion (s.sp + 600#64) 208 ∗
       memRegion (s.sp + 808#64) 24 ∗
       (s.readReg64 (.gpr 21#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F)
      post := by
  induction n with
  | zero =>
    intro s m j al at' ty ak aw2 aw3 F target post hm hjn hpc hrun hal h23 h25 h28 h29 hl hi hc hj
      hnext
    have hj14 : j = 14 := by omega
    subst hj14
    refine fstep hmc hs24 s seed m hseed hm layer tree i c 14#32 al at' ty ak aw2 aw3 F target post
      hpc hrun hal h23 h25 h28 h29 hl hi hc (by rw [hj]; decide) ?_
    intro s' hpc' hrun' hal' hsp' _ hk'
    exact hnext s' (by rw [hpc']; decide) hrun' hal' hsp' hk'
  | succ n ih =>
    intro s m j al at' ty ak aw2 aw3 F target post hm hjn hpc hrun hal h23 h25 h28 h29 hl hi hc hj
      hnext
    have hj' : (s.readReg64 (.gpr 19#5)).truncate 32 = BitVec.ofNat 32 j := by
      rw [hj]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    refine fstep hmc hs24 s seed m hseed hm layer tree i c (BitVec.ofNat 32 j) al at' ty ak aw2 aw3
      F target post hpc hrun hal h23 h25 h28 h29 hl hi hc hj' ?_
    intro s' hpc' hrun' hal' hsp' hx19' hk'
    have hne : ¬ (BitVec.ofNat 32 j + 1#32 = 15#32) := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp only [hne, ite_false] at hpc'
    have r : ∀ r ∈ KS, s'.readReg64 (.gpr r) = s.readReg64 (.gpr r) := hk'.1
    have e20 := r 20#5 (by decide)
    have e21 := r 21#5 (by decide)
    have e22 := r 22#5 (by decide)
    have e23 := r 23#5 (by decide)
    have e24 := r 24#5 (by decide)
    have e25 := r 25#5 (by decide)
    have e28 := r 28#5 (by decide)
    rw [← hsp', ← e21]
    refine ih s' (Fh seed layer tree i c (BitVec.ofNat 32 j) m) (j + 1) layer tree 0#32 i c
      (BitVec.ofNat 32 j) F target post (by simp) (by omega) hpc' hrun' hal'
      (by rw [e23, h23, hsp']) (by rw [e25, h25, hsp']) (by rw [e28, h28, hsp'])
      (by rw [hk'.2.1, h29, hsp'])
      (by rw [e20, hl]) (by rw [e24, hi]) (by rw [e22, hc])
      (by rw [hx19']; apply BitVec.eq_of_toNat_eq; simp; omega) ?_
    intro s2 hpc2 hrun2 hal2 hsp2 hk2
    have := hnext s2 hpc2 hrun2 hal2 (hsp2.trans hsp') (hk'.trans hk2)
    rw [hsp2, hsp', e21] at *
    exact this

end Harness.Shake.Xpk24
