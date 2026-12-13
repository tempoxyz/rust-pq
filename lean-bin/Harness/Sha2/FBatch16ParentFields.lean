import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16ParentRegs
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

namespace Reduce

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
set_option maxHeartbeats 36000000 in
theorem parentFields (s : State) (d : Info) (h a m j : Nat) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bb94#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Inner s a m j)
    (next : ∀ (t : State) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 : BitVec 8),
      b0 = 0#8 →
      b1 = d.tree.extractLsb' 56 8 →
      b2 = d.tree.extractLsb' 48 8 →
      b3 = d.tree.extractLsb' 40 8 →
      b4 = d.tree.extractLsb' 32 8 →
      b5 = d.tree.extractLsb' 24 8 →
      b6 = d.tree.extractLsb' 16 8 →
      b7 = d.tree.extractLsb' 8 8 →
      b8 = d.tree.extractLsb' 0 8 →
      b9 = 3#8 →
      b10 = d.kp.extractLsb' 24 8 →
      b11 = d.kp.extractLsb' 16 8 →
      b12 = d.kp.extractLsb' 8 8 →
      b13 = d.kp.extractLsb' 0 8 →
      b14 = (BitVec.ofNat 32 (h+1)).extractLsb' 24 8 →
      b15 = (BitVec.ofNat 32 (h+1)).extractLsb' 16 8 →
      b16 = (BitVec.ofNat 32 (h+1)).extractLsb' 8 8 →
      b17 = (BitVec.ofNat 32 (h+1)).extractLsb' 0 8 →
      b18 = (BitVec.ofNat 32 (a+j)).extractLsb' 24 8 →
      b19 = (BitVec.ofNat 32 (a+j)).extractLsb' 16 8 →
      b20 = (BitVec.ofNat 32 (a+j)).extractLsb' 8 8 →
      b21 = (BitVec.ofNat 32 (a+j)).extractLsb' 0 8 →
      t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21bc58#64 →
      t.readReg64 (.gpr 0#5) = ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 22#64) →
      t.readReg64 (.gpr 1#5) = (s.sp + BitVec.ofNat 64 (9456+32*j)) →
      t.readReg64 (.gpr 2#5) = 16#64 →
      Place t a m j → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Pad s.sp d h ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦₈ b0) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 1#64) ↦₈ b1) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 2#64) ↦₈ b2) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 3#64) ↦₈ b3) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 4#64) ↦₈ b4) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 5#64) ↦₈ b5) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 6#64) ↦₈ b6) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 7#64) ↦₈ b7) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 8#64) ↦₈ b8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 9#64) ↦₈ b9) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 10#64) ↦₈ b10) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 11#64) ↦₈ b11) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 12#64) ↦₈ b12) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 13#64) ↦₈ b13) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 14#64) ↦₈ b14) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 15#64) ↦₈ b15) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 16#64) ↦₈ b16) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 17#64) ↦₈ b17) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 18#64) ↦₈ b18) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 19#64) ↦₈ b19) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 20#64) ↦₈ b20) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 21#64) ↦₈ b21) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Pad s.sp d h ∗
       ((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ↦₈ z0) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 1#64) ↦₈ z1) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 2#64) ↦₈ z2) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 3#64) ↦₈ z3) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 4#64) ↦₈ z4) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 5#64) ↦₈ z5) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 6#64) ↦₈ z6) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 7#64) ↦₈ z7) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 8#64) ↦₈ z8) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 9#64) ↦₈ z9) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 10#64) ↦₈ z10) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 11#64) ↦₈ z11) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 12#64) ↦₈ z12) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 13#64) ↦₈ z13) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 14#64) ↦₈ z14) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 15#64) ↦₈ z15) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 16#64) ↦₈ z16) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 17#64) ↦₈ z17) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 18#64) ↦₈ z18) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 19#64) ↦₈ z19) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 20#64) ↦₈ z20) ∗
       (((s.sp + 240#64 + BitVec.ofNat 64 (64*j)) + 21#64) ↦₈ z21) ∗ F) post := by
  have hcode := fBatch16_hasCode
  obtain ⟨x19, x20, x21, x22, x24, x25, x26, x27, x28, x29⟩ := r
  simp only [Pad] at next ⊢
  wp_sym_steps 49
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · exact Vec.rb0 d.tree
  · exact Vec.rb1 d.tree
  · exact Vec.rb2 d.tree
  · exact Vec.rb3 d.tree
  · exact Vec.rb4 d.tree
  · exact Vec.rb5 d.tree
  · exact Vec.rb6 d.tree
  · exact Vec.rb7 d.tree
  · rfl
  · exact byK0 d.kp
  · exact byK1 d.kp
  · exact byK2 d.kp
  · exact byK3 d.kp
  · exact get0 _
  · exact get1 _
  · exact get2 _
  · exact get3 _
  · clear hcode hpc hrun hal next x19 x20 x21 x22 x24 x25 x26 x27 x28 x29; simp only [Vec.rvbe, show BitVec.setWidth 32 (BitVec.ofNat 64 (a+j)) = BitVec.ofNat 32 (a+j) from by apply BitVec.eq_of_toNat_eq;simp]; generalize (BitVec.ofNat 32 (a+j)) = w; simp only [
      List.foldl_cons, List.foldl_nil,
      List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul]
    simp only [be32]; bv_slice
  · clear hcode hpc hrun hal next x19 x20 x21 x22 x24 x25 x26 x27 x28 x29; simp only [Vec.rvbe, show BitVec.setWidth 32 (BitVec.ofNat 64 (a+j)) = BitVec.ofNat 32 (a+j) from by apply BitVec.eq_of_toNat_eq;simp]; generalize (BitVec.ofNat 32 (a+j)) = w; simp (config := { decide := true }) only [evalSimdDupScalar, getSimdLane, ite_true, ite_false]
    simp only [
      List.foldl_cons, List.foldl_nil,
      List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceShiftRight, Nat.reduceMul]
    simp only [show (1#128 <<< 16) - 1#128 = 65535#128 from by decide]
    simp only [be32]; bv_slice
  · clear hcode hpc hrun hal next x19 x20 x21 x22 x24 x25 x26 x27 x28 x29; simp only [Vec.rvbe, show BitVec.setWidth 32 (BitVec.ofNat 64 (a+j)) = BitVec.ofNat 32 (a+j) from by apply BitVec.eq_of_toNat_eq;simp]; generalize (BitVec.ofNat 32 (a+j)) = w; simp (config := { decide := true }) only [evalSimdDupScalar, getSimdLane, ite_true, ite_false]
    simp only [
      List.foldl_cons, List.foldl_nil,
      List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceShiftRight, Nat.reduceMul]
    simp only [show (1#128 <<< 16) - 1#128 = 65535#128 from by decide]
    simp only [be32]; bv_slice
  · clear hcode hpc hrun hal next x19 x20 x21 x22 x24 x25 x26 x27 x28 x29; simp only [Vec.rvbe, show BitVec.setWidth 32 (BitVec.ofNat 64 (a+j)) = BitVec.ofNat 32 (a+j) from by apply BitVec.eq_of_toNat_eq;simp]; generalize (BitVec.ofNat 32 (a+j)) = w; simp (config := { decide := true }) only [evalSimdDupScalar, getSimdLane, ite_true, ite_false]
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
  · simp only [wp_norm]
    rw [BitVec.ofNat_add (9456+32*j),← BitVec.add_assoc,BitVec.add_sub_cancel]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]

end Reduce

end Harness.Sha2.FBatch16
