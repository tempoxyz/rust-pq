import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Regs
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.ThashVals16
arm64_proof_prelude

private theorem byK0 (w : BitVec 32) :
    BitVec.truncate 8 (be32 w) = w.extractLsb' 24 8 := by
  unfold be32
  bv_slice

private theorem byK1 (w : BitVec 32) :
    BitVec.truncate 8 ((be32 w) >>> 8) = w.extractLsb' 16 8 := by
  unfold be32
  bv_slice

private theorem byK2 (w : BitVec 32) :
    BitVec.truncate 8 ((be32 w) >>> 16) = w.extractLsb' 8 8 := by
  unfold be32
  bv_slice

private theorem byK3 (w : BitVec 32) :
    BitVec.truncate 8 ((be32 w) >>> 24) = w.extractLsb' 0 8 := by
  unfold be32
  bv_slice

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
theorem fields (s : State) (d : Args) (i : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e928#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Index s d i)
    (next : ∀ (t : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8),
      b0 = d.layer.extractLsb' 0 8 →
      b1 = d.tree.extractLsb' 56 8 →
      b2 = d.tree.extractLsb' 48 8 →
      b3 = d.tree.extractLsb' 40 8 →
      b4 = d.tree.extractLsb' 32 8 →
      b5 = d.tree.extractLsb' 24 8 →
      b6 = d.tree.extractLsb' 16 8 →
      b7 = d.tree.extractLsb' 8 8 →
      b8 = d.tree.extractLsb' 0 8 →
      b9 = d.typ.extractLsb' 0 8 →
      b10 = d.kp.extractLsb' 24 8 →
      b11 = d.kp.extractLsb' 16 8 →
      b12 = d.kp.extractLsb' 8 8 →
      b13 = d.kp.extractLsb' 0 8 →
      b14 = 0#8 →
      b15 = 0#8 →
      b16 = 0#8 →
      b17 = 0#8 →
      b18 = (BitVec.ofNat 32 (d.index i)).extractLsb' 24 8 →
      b19 = (BitVec.ofNat 32 (d.index i)).extractLsb' 16 8 →
      b20 = (BitVec.ofNat 32 (d.index i)).extractLsb' 8 8 →
      b21 = (BitVec.ofNat 32 (d.index i)).extractLsb' 0 8 →
      t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21e9e0#64 →
      t.readReg64 (.gpr 0#5) = ((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 22#64) →
      t.readReg64 (.gpr 1#5) = (d.sigp + BitVec.ofNat 64 (d.start 24 i)) →
      t.readReg64 (.gpr 2#5) = 24#64 →
      Target t d i → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Shifts s.sp d ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) ↦₈ b0) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 1#64) ↦₈ b1) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 2#64) ↦₈ b2) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 3#64) ↦₈ b3) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 4#64) ↦₈ b4) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 5#64) ↦₈ b5) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 6#64) ↦₈ b6) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 7#64) ↦₈ b7) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 8#64) ↦₈ b8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 9#64) ↦₈ b9) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 10#64) ↦₈ b10) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 11#64) ↦₈ b11) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 12#64) ↦₈ b12) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 13#64) ↦₈ b13) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 14#64) ↦₈ b14) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 15#64) ↦₈ b15) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 16#64) ↦₈ b16) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 17#64) ↦₈ b17) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 18#64) ↦₈ b18) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 19#64) ↦₈ b19) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 20#64) ↦₈ b20) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 21#64) ↦₈ b21) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Shifts s.sp d ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 1#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 2#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 3#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 4#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 5#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 6#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 7#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 8#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 9#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 10#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 11#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 12#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 13#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 14#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 15#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 16#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 17#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 18#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 19#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 20#64) ↦₈ 0#8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*i)) + 21#64) ↦₈ 0#8) ∗ F) post := by
  have hcode := fpk24_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28⟩ := r
  simp only [Shifts] at next ⊢
  wp_sym_steps 46
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Vec.tr8 d.layer
  · exact Vec.rb0 d.tree
  · exact Vec.rb1 d.tree
  · exact Vec.rb2 d.tree
  · exact Vec.rb3 d.tree
  · exact Vec.rb4 d.tree
  · exact Vec.rb5 d.tree
  · exact Vec.rb6 d.tree
  · exact Vec.rb7 d.tree
  · exact Vec.tr8 d.typ
  · exact byK0 d.kp
  · exact byK1 d.kp
  · exact byK2 d.kp
  · exact byK3 d.kp
  · rfl
  · rfl
  · rfl
  · rfl
  · clear hcode hpc hrun hal next x19 x20 x21 x22 x23 x24 x25 x26 x27 x28; simp only [Vec.rvbe, show BitVec.setWidth 32 (BitVec.ofNat 64 (d.index i)) = BitVec.ofNat 32 (d.index i) from by apply BitVec.eq_of_toNat_eq;simp]; generalize (BitVec.ofNat 32 (d.index i)) = w; simp only [
      List.foldl_cons, List.foldl_nil,
      List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul]
    simp only [be32]; bv_slice
  · clear hcode hpc hrun hal next x19 x20 x21 x22 x23 x24 x25 x26 x27 x28; simp only [Vec.rvbe, show BitVec.setWidth 32 (BitVec.ofNat 64 (d.index i)) = BitVec.ofNat 32 (d.index i) from by apply BitVec.eq_of_toNat_eq;simp]; generalize (BitVec.ofNat 32 (d.index i)) = w; simp (config := { decide := true }) only [evalSimdDupScalar, getSimdLane, ite_true, ite_false]
    simp only [
      List.foldl_cons, List.foldl_nil,
      List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceShiftRight, Nat.reduceMul]
    simp only [show (1#128 <<< 16) - 1#128 = 65535#128 from by decide]
    simp only [be32]; bv_slice
  · clear hcode hpc hrun hal next x19 x20 x21 x22 x23 x24 x25 x26 x27 x28; simp only [Vec.rvbe, show BitVec.setWidth 32 (BitVec.ofNat 64 (d.index i)) = BitVec.ofNat 32 (d.index i) from by apply BitVec.eq_of_toNat_eq;simp]; generalize (BitVec.ofNat 32 (d.index i)) = w; simp (config := { decide := true }) only [evalSimdDupScalar, getSimdLane, ite_true, ite_false]
    simp only [
      List.foldl_cons, List.foldl_nil,
      List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceShiftRight, Nat.reduceMul]
    simp only [show (1#128 <<< 16) - 1#128 = 65535#128 from by decide]
    simp only [be32]; bv_slice
  · clear hcode hpc hrun hal next x19 x20 x21 x22 x23 x24 x25 x26 x27 x28; simp only [Vec.rvbe, show BitVec.setWidth 32 (BitVec.ofNat 64 (d.index i)) = BitVec.ofNat 32 (d.index i) from by apply BitVec.eq_of_toNat_eq;simp]; generalize (BitVec.ofNat 32 (d.index i)) = w; simp (config := { decide := true }) only [evalSimdDupScalar, getSimdLane, ite_true, ite_false]
    simp only [
      List.foldl_cons, List.foldl_nil,
      List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceShiftRight, Nat.reduceMul]
    simp only [show (1#128 <<< 16) - 1#128 = 65535#128 from by decide]
    simp only [be32]; bv_slice
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]

end Harness.Sha2.Fpk24
