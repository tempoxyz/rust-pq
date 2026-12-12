import Harness.Sha2.Thash24Code
import Harness.Sha2.Kg24Ref
import Harness.Sha2.Kg24Specs
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Thash24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 19000000 in
set_option maxRecDepth 100000 in
theorem scatter_tail (s : State) (ptr : BitVec 64) (_layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (len : Nat) (hpos : 22 < len) (hlen : len < 2^28)
    (o7 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 : BitVec 8) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221778#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hv0 : s.readVReg128 0#5 = (be32 w3 >>> 16) ++ (be32 w3 >>> 8) ++ be32 w3 ++ (be32 w2 >>> 24))
    (hx10 : s.readReg64 (.gpr 10#5) = 22#64)
    (hx11 : s.readReg64 (.gpr 11#5) = ptr)
    (hx12 : s.readReg64 (.gpr 12#5) = (ptr + 5#64))
    (hx13 : s.readReg64 (.gpr 13#5) = rev64 tree >>> 48)
    (hx14 : s.readReg64 (.gpr 14#5) = ptr)
    (hx15 : s.readReg64 (.gpr 15#5) = w2.extractLsb' 8 8 ++ w2.extractLsb' 16 8 ++ w2.extractLsb' 24 8 ++ kp.extractLsb' 0 8 ++ kp.extractLsb' 8 8 ++ kp.extractLsb' 16 8 ++ kp.extractLsb' 24 8 ++ typ.extractLsb' 0 8)
    (hx24 : s.readReg64 (.gpr 24#5) = 22#64)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (next : ∀ (t : State) (b7 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 : BitVec 8),
      b7 = tree.extractLsb' 8 8 →
      b9 = typ.extractLsb' 0 8 →
      b10 = kp.extractLsb' 24 8 →
      b11 = kp.extractLsb' 16 8 →
      b12 = kp.extractLsb' 8 8 →
      b13 = kp.extractLsb' 0 8 →
      b14 = w2.extractLsb' 24 8 →
      b15 = w2.extractLsb' 16 8 →
      b16 = w2.extractLsb' 8 8 →
      b17 = w2.extractLsb' 0 8 →
      b18 = w3.extractLsb' 24 8 →
      b19 = w3.extractLsb' 16 8 →
      b20 = w3.extractLsb' 8 8 →
      t.pc = 0x221840#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((ptr + 7#64) ↦₈ b7) ∗
       ((ptr + 9#64) ↦₈ b9) ∗
       ((ptr + 10#64) ↦₈ b10) ∗
       ((ptr + 11#64) ↦₈ b11) ∗
       ((ptr + 12#64) ↦₈ b12) ∗
       ((ptr + 13#64) ↦₈ b13) ∗
       ((ptr + 14#64) ↦₈ b14) ∗
       ((ptr + 15#64) ↦₈ b15) ∗
       ((ptr + 16#64) ↦₈ b16) ∗
       ((ptr + 17#64) ↦₈ b17) ∗
       ((ptr + 18#64) ↦₈ b18) ∗
       ((ptr + 19#64) ↦₈ b19) ∗
       ((ptr + 20#64) ↦₈ b20) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((ptr + 7#64) ↦₈ o7) ∗
       ((ptr + 9#64) ↦₈ o9) ∗
       ((ptr + 10#64) ↦₈ o10) ∗
       ((ptr + 11#64) ↦₈ o11) ∗
       ((ptr + 12#64) ↦₈ o12) ∗
       ((ptr + 13#64) ↦₈ o13) ∗
       ((ptr + 14#64) ↦₈ o14) ∗
       ((ptr + 15#64) ↦₈ o15) ∗
       ((ptr + 16#64) ↦₈ o16) ∗
       ((ptr + 17#64) ↦₈ o17) ∗
       ((ptr + 18#64) ↦₈ o18) ∗
       ((ptr + 19#64) ↦₈ o19) ∗
       ((ptr + 20#64) ↦₈ o20) ∗ F) post := by
  have hcode := thash24_hasCode
  have hlt : (0#64).ult (BitVec.ofNat 64 len) = true := by
    unfold BitVec.ult
    simp only [decide_eq_true_eq,BitVec.toNat_ofNat];omega
  wp_sym_steps 27
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Vec.rb6 tree
  · clear next hcode hv0 hx10 hx11 hx12 hx13 hx14 hx15 hx24 hx21 hpc hrun hal hlt; bv_slice
  · clear next hcode hv0 hx10 hx11 hx12 hx13 hx14 hx15 hx24 hx21 hpc hrun hal hlt; bv_slice
  · clear next hcode hv0 hx10 hx11 hx12 hx13 hx14 hx15 hx24 hx21 hpc hrun hal hlt; bv_slice
  · clear next hcode hv0 hx10 hx11 hx12 hx13 hx14 hx15 hx24 hx21 hpc hrun hal hlt; bv_slice
  · clear next hcode hv0 hx10 hx11 hx12 hx13 hx14 hx15 hx24 hx21 hpc hrun hal hlt; bv_slice
  · clear next hcode hv0 hx10 hx11 hx12 hx13 hx14 hx15 hx24 hx21 hpc hrun hal hlt; bv_slice
  · clear next hcode hv0 hx10 hx11 hx12 hx13 hx14 hx15 hx24 hx21 hpc hrun hal hlt; bv_slice
  · clear next hcode hv0 hx10 hx11 hx12 hx13 hx14 hx15 hx24 hx21 hpc hrun hal hlt; bv_slice
  · clear next hcode hv0 hx10 hx11 hx12 hx13 hx14 hx15 hx24 hx21 hpc hrun hal hlt; simp only [
      List.foldl_cons, List.foldl_nil,
      List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul]
    simp only [be32]; bv_slice
  · clear next hcode hv0 hx10 hx11 hx12 hx13 hx14 hx15 hx24 hx21 hpc hrun hal hlt; simp (config := { decide := true }) only [evalSimdDupScalar, getSimdLane, ite_true, ite_false]
    simp only [
      List.foldl_cons, List.foldl_nil,
      List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceShiftRight, Nat.reduceMul]
    simp only [show (1#128 <<< 16) - 1#128 = 65535#128 from by decide]
    simp only [be32]; bv_slice
  · clear next hcode hv0 hx10 hx11 hx12 hx13 hx14 hx15 hx24 hx21 hpc hrun hal hlt; simp (config := { decide := true }) only [evalSimdDupScalar, getSimdLane, ite_true, ite_false]
    simp only [
      List.foldl_cons, List.foldl_nil,
      List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceShiftRight, Nat.reduceMul]
    simp only [show (1#128 <<< 16) - 1#128 = 65535#128 from by decide]
    simp only [be32]; bv_slice
  · clear next hcode hv0 hx10 hx11 hx12 hx13 hx14 hx15 hx24 hx21 hpc hrun hal hlt; simp (config := { decide := true }) only [evalSimdDupScalar, getSimdLane, ite_true, ite_false]
    simp only [
      List.foldl_cons, List.foldl_nil,
      List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, Nat.reduceMul]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceShiftRight, Nat.reduceMul]
    simp only [show (1#128 <<< 16) - 1#128 = 65535#128 from by decide]
    simp only [be32]; bv_slice
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · k_stepped10

end Harness.Sha2.Thash24
