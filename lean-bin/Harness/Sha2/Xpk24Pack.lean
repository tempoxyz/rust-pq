import Harness.Sha2.Xpk24Code
import Harness.Sha2.Xpk24Math
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Sha2.Xpk24Fields
import Harness.Sha2.Xpk24Pad
import Harness.Sha2.SkBlocks24Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.ThashVals16 Harness.Sha2.SkBlocks24
arm64_proof_prelude

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem fields_bytes (s : State) (sigp : BitVec 64) (len : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (k : Nat) (hk : k < 51)
    (hs : 1224 ≤ len) (hL : len < 2^32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220478#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Regs s sigp len tree kp k)
    (next : ∀ (t : State), t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x22050c#64 →
      t.readReg64 (.gpr 0#5) = ((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 22#64) →
      t.readReg64 (.gpr 1#5) = (sigp + BitVec.ofNat 64 (24 * k)) →
      t.readReg64 (.gpr 2#5) = 24#64 →
      CopyRegs t sigp len tree kp k →
      SepWP Harness.Text.textProg target t
      (Slots s.sp len layer tree kp ∗
       ((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) ↦ₛ adc layer tree 0#32 kp (BitVec.ofNat 32 k) 0#32) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Slots s.sp len layer tree kp ∗
       ((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) ↦ₛ List.replicate 22 0#8) ∗ F) post := by
  rw [adc_k _ _ _ _ hk,pts22] at next
  rw [show List.replicate 22 0#8 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] from rfl,pts22]
  refine fields s sigp len layer tree kp k hk (by omega) hL F target post hpc hrun hal r ?_
  intro t b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  subst b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21
  exact next t

theorem pad_bytes (hms : MemsetOk) (s : State) (sigp : BitVec 64) (len : Nat) (tree : BitVec 64) (kp : BitVec 32) (k : Nat) (hk : k < 51)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22050c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : CopyRegs s sigp len tree kp k)
    (next : ∀ (t : State), t.pc = (if k+1 = 51 then 0x220538#64 else 0x220478#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Regs t sigp len tree kp (k+1) →
      SepWP Harness.Text.textProg target t
      ((((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 46#64) ↦₈ 128#8) ∗
       (((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 47#64) ↦ₛ List.replicate 15 0#8) ∗
       (((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 62#64) ↦₈ 3#8) ∗
       (((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 63#64) ↦₈ 112#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 46#64) ↦₈ 0#8) ∗
       (((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 47#64) ↦ₛ List.replicate 15 0#8) ∗
       (((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 304#64 + BitVec.ofNat 64 (64 * k)) + 63#64) ↦₈ 0#8) ∗ F) post := by
  rw [sepConj_left_comm] at next ⊢
  refine SepWP.weaken_pre (sepConj_mono_left (pointsToBytes_entails_memRegion _ _)) ?_
  simp only [List.length_replicate]
  exact pad hms s sigp len tree kp k hk F target post hpc hrun hal r next

end Harness.Sha2.Xpk24
