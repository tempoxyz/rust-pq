import Harness.Sha2.Xpk16Code
import Harness.Sha2.Xpk16Math
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Sha2.Xpk16Regs
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.ThashVals16
arm64_proof_prelude

private theorem key_byte0 (kp : BitVec 32) :
    (0#64 ++ (((be32 kp).extractLsb' 24 16) ++ ((be32 kp).extractLsb' 16 16) ++ ((be32 kp).extractLsb' 8 16) ++ ((be32 kp).extractLsb' 0 16))).extractLsb' 0 8 = kp.extractLsb' 24 8 := by
  unfold be32
  bv_slice

private theorem key_byte1 (kp : BitVec 32) :
    (0#64 ++ BitVec.setWidth 64 (((be32 kp).extractLsb' 8 16))).extractLsb' 0 8 = kp.extractLsb' 16 8 := by
  unfold be32
  bv_slice

private theorem key_byte2 (kp : BitVec 32) :
    (0#64 ++ BitVec.setWidth 64 (((be32 kp).extractLsb' 16 16))).extractLsb' 0 8 = kp.extractLsb' 8 8 := by
  unfold be32
  bv_slice

private theorem key_byte3 (kp : BitVec 32) :
    (0#64 ++ BitVec.setWidth 64 (((be32 kp).extractLsb' 24 16))).extractLsb' 0 8 = kp.extractLsb' 0 8 := by
  unfold be32
  bv_slice

private theorem offset (x y : BitVec 64) : x + (y - 2240#64) + 2262#64 = x + y + 22#64 := by bv_omega

private theorem start (x y : BitVec 64) : x + (y - 2240#64) = x + y - 2240#64 := by bv_omega

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 32000 in
theorem fields (s : State) (sigp : BitVec 64) (len : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (k : Nat) (hk : k < 35) (safe : 35 ≤ len / 16) (bound : len < 2^32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218e18#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Regs s sigp len tree kp k)
    (next : ∀ (t : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8),
      b0 = layer.extractLsb' 0 8 →
      b1 = tree.extractLsb' 56 8 →
      b2 = tree.extractLsb' 48 8 →
      b3 = tree.extractLsb' 40 8 →
      b4 = tree.extractLsb' 32 8 →
      b5 = tree.extractLsb' 24 8 →
      b6 = tree.extractLsb' 16 8 →
      b7 = tree.extractLsb' 8 8 →
      b8 = tree.extractLsb' 0 8 →
      b9 = 0#8 →
      b10 = kp.extractLsb' 24 8 →
      b11 = kp.extractLsb' 16 8 →
      b12 = kp.extractLsb' 8 8 →
      b13 = kp.extractLsb' 0 8 →
      b14 = 0#8 →
      b15 = 0#8 →
      b16 = 0#8 →
      b17 = BitVec.ofNat 8 k →
      b18 = 0#8 →
      b19 = 0#8 →
      b20 = 0#8 →
      b21 = 0#8 →
      t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 .lr = 0x218ea8#64 →
      t.readReg64 (.gpr 0#5) = ((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 22#64) →
      t.readReg64 (.gpr 1#5) = (sigp + BitVec.ofNat 64 (16 * k)) →
      t.readReg64 (.gpr 2#5) = 16#64 →
      CopyRegs t sigp len tree kp k →
      SepWP Harness.Text.textProg target t
      (Slots s.sp len layer tree kp ∗
       ((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) ↦₈ b0) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 1#64) ↦₈ b1) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 2#64) ↦₈ b2) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 3#64) ↦₈ b3) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 4#64) ↦₈ b4) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 5#64) ↦₈ b5) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 6#64) ↦₈ b6) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 7#64) ↦₈ b7) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 8#64) ↦₈ b8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 9#64) ↦₈ b9) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 10#64) ↦₈ b10) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 11#64) ↦₈ b11) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 12#64) ↦₈ b12) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 13#64) ↦₈ b13) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 14#64) ↦₈ b14) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 15#64) ↦₈ b15) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 16#64) ↦₈ b16) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 17#64) ↦₈ b17) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 18#64) ↦₈ b18) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 19#64) ↦₈ b19) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 20#64) ↦₈ b20) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 21#64) ↦₈ b21) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Slots s.sp len layer tree kp ∗
       ((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 1#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 2#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 3#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 4#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 5#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 6#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 7#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 8#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 9#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 10#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 11#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 12#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 13#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 14#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 15#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 16#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 17#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 18#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 19#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 20#64) ↦₈ 0#8) ∗
       (((s.sp + 208#64 + BitVec.ofNat 64 (64 * k)) + 21#64) ↦₈ 0#8) ∗ F) post := by
  have hcode := xpk16_hasCode
  obtain ⟨x19, x20, x22, x23, x24, x25, x26, x27, x28, x29⟩ := r
  have n1 : BitVec.ofNat 64 (len / 16) ≠ BitVec.ofNat 64 k := by
    intro eq; have := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat] at this; omega

  simp only [Slots] at next ⊢
  wp_sym_steps 36
  all_goals try exact False.elim (n1 (by assumption))
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Vec.tr8 layer
  · exact Vec.rb0 tree
  · exact Vec.rb1 tree
  · exact Vec.rb2 tree
  · exact Vec.rb3 tree
  · exact Vec.rb4 tree
  · exact Vec.rb5 tree
  · exact Vec.rb6 tree
  · exact Vec.rb7 tree
  · rfl
  · exact key_byte0 kp
  · exact key_byte1 kp
  · exact key_byte2 kp
  · exact key_byte3 kp
  · rfl
  · rfl
  · rfl
  · simp [wp_norm]
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm] <;> exact offset _ _
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> first | assumption | exact start _ _

end Harness.Sha2.Xpk16
