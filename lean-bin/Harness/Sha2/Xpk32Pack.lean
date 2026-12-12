import Harness.Sha2.Xpk32Code
import Harness.Sha2.Xpk32Math
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Sha2.Xpk32Fields
import Harness.Sha2.Xpk32Pad
import Harness.Sha2.SkBlocks32Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.ThashVals16 Harness.Sha2.SkBlocks32
arm64_proof_prelude

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem fields_bytes (s : State) (sigp : BitVec 64) (len : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (k : Nat) (hk : k < 67)
    (hs : 2144 ≤ len) (hL : len < 2^32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2274bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Regs s sigp len tree kp k)
    (next : ∀ (t : State), t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x227568#64 →
      t.readReg64 (.gpr 0#5) = ((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 22#64) →
      t.readReg64 (.gpr 1#5) = (sigp + BitVec.ofNat 64 (32 * k)) →
      t.readReg64 (.gpr 2#5) = 32#64 →
      CopyRegs t sigp len tree kp k →
      SepWP Harness.Text.textProg target t
      (Slots s.sp len layer tree kp ∗
       ((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) ↦ₛ adc layer tree 0#32 kp (BitVec.ofNat 32 k) 0#32) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Slots s.sp len layer tree kp ∗
       ((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) ↦ₛ List.replicate 22 0#8) ∗ F) post := by
  rw [adc_k _ _ _ _ hk,pts22] at next
  rw [show List.replicate 22 0#8 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] from rfl,pts22]
  refine fields s sigp len layer tree kp k hk (by omega) hL F target post hpc hrun hal r ?_
  intro t b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  subst b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21
  exact next t

theorem seven (p : BitVec 64) :
    ((p + 55#64) ↦ₛ List.replicate 7 0#8) =
      (((p + 55#64) ↦₈ 0#8) ∗
       ((p + 56#64) ↦₈ 0#8) ∗
       ((p + 57#64) ↦₈ 0#8) ∗
       ((p + 58#64) ↦₈ 0#8) ∗
       ((p + 59#64) ↦₈ 0#8) ∗
       ((p + 60#64) ↦₈ 0#8) ∗
       ((p + 61#64) ↦₈ 0#8)) := by
  rw [show List.replicate 7 0#8 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] from rfl]
  simp only [pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,BitVec.add_assoc,BitVec.reduceAdd]

theorem pad_bytes (hms : MemsetOk) (s : State) (sigp : BitVec 64) (len : Nat) (tree : BitVec 64) (kp : BitVec 32) (k : Nat) (hk : k < 67)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227568#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : CopyRegs s sigp len tree kp k)
    (next : ∀ (t : State), t.pc = (if k+1 = 67 then 0x2275ac#64 else 0x2274bc#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Regs t sigp len tree kp (k+1) →
      SepWP Harness.Text.textProg target t
      ((((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 54#64) ↦₈ 128#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 55#64) ↦ₛ List.replicate 7 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 62#64) ↦₈ 3#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 63#64) ↦₈ 176#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 54#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 55#64) ↦ₛ List.replicate 7 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 62#64) ↦₈ 0#8) ∗
       (((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) + 63#64) ↦₈ 0#8) ∗ F) post := by
  rw [seven] at next ⊢
  simp only [sepConj_assoc] at next ⊢
  exact pad hms s sigp len tree kp k hk F target post hpc hrun hal r next

end Harness.Sha2.Xpk32
