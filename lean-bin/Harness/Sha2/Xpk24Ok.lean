import Harness.Sha2.Xpk24Init
import Harness.Sha2.Xpk24Reconstruct
import Harness.Perm
import Harness.Sha2.Xpk24Start
import Harness.Sha2.Xpk24EnterOk
import Harness.Sha2.Xpk24Epi
import Harness.Sha2.Xpk24Derive
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

/-- XMSS public-key recovery: the first 1224 bytes supply 51 WOTS+
elements. The next hp blocks form the authentication path. -/
def xpk24Spec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) ×
    List (BitVec 8) × List (BitVec 8) × BitVec 32 × BitVec 64 × BitVec 32 × Nat × Nat) where
  pre := fun (out, sigp, msgp, seed, sig, msg, pk, layer, tree, kp, hp, off0) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧
       s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 hp ∧
       (s0.readReg64 (.gpr 2#5)).truncate 32 = kp ∧
       s0.readReg64 (.gpr 3#5) = sigp ∧
       s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 sig.length ∧
       s0.readReg64 (.gpr 5#5) = msgp ∧
       s0.readReg64 (.gpr 6#5) = seed ∧
       s0.readReg64 (.gpr 7#5) = tree ∧
       pk.length = 24 ∧
       msg.length = 24 ∧
       1224+24*hp ≤ sig.length ∧
       sig.length < 2^32 ∧
       0 < hp ∧
       hp < 2^20 ∧
       off0 + 1400 ≤ 0x1000000⌝ ∗
       (sigp ↦ₛ sig) ∗
       (msgp ↦ₛ msg) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       (s0.sp ↦₃₂ layer) ∗
       HeapAt off0 ∗
       stackFrameAt s0.sp 10048 ∗
       memRegion out 24
  post := fun (out, sigp, msgp, seed, sig, msg, pk, layer, tree, kp, hp, off0) s0 _ =>
    (out ↦ₛ (root pk layer tree kp sig msg hp)) ∗
       (sigp ↦ₛ sig) ∗
       (msgp ↦ₛ msg) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       (s0.sp ↦₃₂ layer) ∗
       (∃∗ off : Nat, ⌜off0 ≤ off ∧ off ≤ 0x1000000 ∧ off ≤ off0 + 1400⌝ ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off) ∗
       stackFrameAt s0.sp 10048

theorem allocation (off0 off : Nat) (a : off0 ≤ off) (b : off ≤ 0x1000000) (d : off ≤ off0 + 1400) :
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off ⊢ (∃∗ off : Nat, ⌜off0 ≤ off ∧ off ≤ 0x1000000 ∧ off ≤ off0 + 1400⌝ ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off) := by
  refine Entails.trans ?_ (Entails.sepExists_intro
    (P := fun o : Nat => ⌜off0 ≤ o ∧ o ≤ 0x1000000 ∧ o ≤ off0 + 1400⌝ ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (o - off0) ∗ HeapAt o) off)
  exact Entails.pure_right ⟨a,b,d⟩ (Entails.refl _)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem xpk24_ok (hmc : MemcpyOk) (hms : MemsetOk) :
    subroutine_ok Harness.Text.textProg 0x220380#64 xpk24Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, sigp, msgp, seed, sig, msg, pk, layer, tree, kp, hp, off0⟩ R s0 hpc hrun hpre hal
  simp only [xpk24Spec] at hpre
  rw [sepConj_assoc,satisfies_pure_sepConj] at hpre
  obtain ⟨⟨x0, x1, x2, x3, x4, x5, x6, x7,_hpk,hm,hs,hL,hp0,hp20,hoff⟩,mem⟩ := hpre
  refine ⟨_,mem,?_⟩
  refine through_wots hmc hms s0 out seed msgp sigp hp off0 layer tree kp pk sig msg (by omega) hm hL hoff (memRegion out 24) _ _ hpc hrun hal x0 x1 x2 x3 x4 x5 x6 x7 ?_
  intro t off tp tr ta ts tv t29 h1 h2 h3
  refine Harness.Sha2.Sched.pre_eq ?_ (derive hmc hms t out seed sigp layer tree kp pk sig msg hp hs hL hp0 hp20
    ((msgp ↦ₛ msg) ∗
       Fifteens ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗
       HeapAt off ∗
       (s0.sp ↦₃₂ layer) ∗
       Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))) _ _ tp tr ta t29 ?_)
  · rw [ts];frame_perm
  intro u upc ur ua us uv
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (finish s0 u
    (memRegion (s0.sp - 4752#64) 4656 ∗
       (out ↦ₛ (root pk layer tree kp sig msg hp)) ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt (s0.sp - 4752#64) skbFrame ∗
       (msgp ↦ₛ msg) ∗
       Fifteens ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗
       HeapAt off ∗
       (s0.sp ↦₃₂ layer)) _ upc ur ua us (uv.trans tv) ?_)
  · frame_perm
  intro v _ _ vs cs
  refine ⟨fun h => Satisfies.mono (sepConj_mono_left ?_) h, vs, cs⟩
  simp only [xpk24Spec]
  refine Entails.trans (sepConj_mono_left (Harness.Shake.Xmss16.saved_frame ..)) ?_
  refine Entails.trans (Entails.of_eq ?_) (Entails.trans (sepConj_mono_left (Q := (out ↦ₛ (root pk layer tree kp sig msg hp)) ∗
       (sigp ↦ₛ sig) ∗
       (msgp ↦ₛ msg) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       (s0.sp ↦₃₂ layer) ∗
       stackFrameAt s0.sp 10048) (allocation off0 off h1 h2 h3)) ?_)
  · rw [stack_layout];frame_perm
  · exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Xpk24
