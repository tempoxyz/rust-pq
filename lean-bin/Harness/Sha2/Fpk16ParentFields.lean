import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentOpen
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude


namespace Path

def Pad (sp : BitVec 64) (d : Args) (j : Nat) : SepProp :=
  ((sp + 368#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 8 16))) ∗
       ((sp + 376#64) ↦₆₄ 0#64) ∗
       ((sp + 384#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 16 16))) ∗
       ((sp + 392#64) ↦₆₄ 0#64) ∗
       ((sp + 400#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 24 16))) ∗
       ((sp + 408#64) ↦₆₄ 0#64) ∗
       ((sp + 416#64) ↦₃₂ d.typ) ∗
       ((sp + 424#64) ↦₃₂ d.layer) ∗
       ((sp + 432#64) ↦₆₄ (((be32 d.kp).extractLsb' 24 16) ++ ((be32 d.kp).extractLsb' 16 16) ++ ((be32 d.kp).extractLsb' 8 16) ++ ((be32 d.kp).extractLsb' 0 16))) ∗
       ((sp + 440#64) ↦₆₄ 0#64) ∗
       ((sp + 448#64) ↦₆₄ BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 8 16))) ∗
       ((sp + 456#64) ↦₆₄ 0#64) ∗
       ((sp + 464#64) ↦₆₄ BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 16 16))) ∗
       ((sp + 472#64) ↦₆₄ 0#64) ∗
       ((sp + 480#64) ↦₆₄ BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 24 16))) ∗
       ((sp + 488#64) ↦₆₄ 0#64) ∗
       ((sp + 496#64) ↦₆₄ (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 24 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 16 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 8 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 0 16))) ∗
       ((sp + 504#64) ↦₆₄ 0#64) ∗
       ((sp + 512#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((sp + 520#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((sp + 536#64) ↦₆₄ d.sigp) ∗
       ((sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length)

def Place (s : State) (d : Args) (j i : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.start 16 i+31+16*j) ∧
  s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (64*i) ∧
  s.readReg64 (.gpr 21#5) = (s.sp + 2784#64) ∧
  s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (atIndex d i (j+1)) ∧
  s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (16*i) ∧
  s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16*(d.a+1)) ∧
  s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (64*d.k) ∧
  s.readReg64 (.gpr 27#5) = (s.sp + 544#64) ∧
  s.readReg64 (.gpr 28#5) = (s.sp + 544#64 + BitVec.ofNat 64 (64*i)) ∧
  s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (4*i)

theorem shrIndex (d : Args) (i j : Nat) (g : Good d 16) (hi : i < d.k) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (atIndex d i j)) >>> 1 =
      BitVec.ofNat 64 (atIndex d i (j+1)) := by
  have := atIndex_bound d i j g hi
  rw [nextIndex]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

theorem get0 (x : BitVec 32) : (0#64 ++ (((be32 x).extractLsb' 24 16) ++ ((be32 x).extractLsb' 16 16) ++ ((be32 x).extractLsb' 8 16) ++ ((be32 x).extractLsb' 0 16))).extractLsb' 0 8 = x.extractLsb' 24 8 := by
  unfold be32
  bv_slice

theorem get1 (x : BitVec 32) : (0#64 ++ BitVec.setWidth 64 (((be32 x).extractLsb' 8 16))).extractLsb' 0 8 = x.extractLsb' 16 8 := by
  unfold be32
  bv_slice

theorem get2 (x : BitVec 32) : (0#64 ++ BitVec.setWidth 64 (((be32 x).extractLsb' 16 16))).extractLsb' 0 8 = x.extractLsb' 8 8 := by
  unfold be32
  bv_slice

theorem get3 (x : BitVec 32) : (0#64 ++ BitVec.setWidth 64 (((be32 x).extractLsb' 24 16))).extractLsb' 0 8 = x.extractLsb' 0 8 := by
  unfold be32
  bv_slice

set_option maxHeartbeats 52000000 in
theorem fields (s : State) (d : Args) (j i : Nat) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 : BitVec 8)
    (g : Good d 16) (hj : j < d.a) (hi : i < d.k)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216dc8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (tree : BitVec.truncate 64 (s.readVReg128 8#5) = rev64 d.tree) (r : Lane s d j i)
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
      b14 = (BitVec.ofNat 32 (j+1)).extractLsb' 24 8 →
      b15 = (BitVec.ofNat 32 (j+1)).extractLsb' 16 8 →
      b16 = (BitVec.ofNat 32 (j+1)).extractLsb' 8 8 →
      b17 = (BitVec.ofNat 32 (j+1)).extractLsb' 0 8 →
      b18 = (BitVec.ofNat 32 (atIndex d i (j+1))).extractLsb' 24 8 →
      b19 = (BitVec.ofNat 32 (atIndex d i (j+1))).extractLsb' 16 8 →
      b20 = (BitVec.ofNat 32 (atIndex d i (j+1))).extractLsb' 8 8 →
      b21 = (BitVec.ofNat 32 (atIndex d i (j+1))).extractLsb' 0 8 →
      t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x216ec4#64 →
      t.readReg64 (.gpr 0#5) = ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 22#64) →
      t.readReg64 (.gpr 1#5) = (if atIndex d i j % 2 = 1 then (d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j)) else (s.sp + BitVec.ofNat 64 (3064+16*i))) →
      t.readReg64 (.gpr 2#5) = 16#64 →
      t.readReg64 (.gpr 26#5) = (if atIndex d i j % 2 = 1 then (s.sp + BitVec.ofNat 64 (3064+16*i)) else (d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j))) →
      Place t d j i → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Pad s.sp d j ∗
       ((s.sp + 2784#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i j)) ∗
       ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) ↦₈ b0) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 1#64) ↦₈ b1) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 2#64) ↦₈ b2) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 3#64) ↦₈ b3) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 4#64) ↦₈ b4) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 5#64) ↦₈ b5) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 6#64) ↦₈ b6) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 7#64) ↦₈ b7) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 8#64) ↦₈ b8) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 9#64) ↦₈ b9) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 10#64) ↦₈ b10) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 11#64) ↦₈ b11) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 12#64) ↦₈ b12) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 13#64) ↦₈ b13) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 14#64) ↦₈ b14) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 15#64) ↦₈ b15) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 16#64) ↦₈ b16) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 17#64) ↦₈ b17) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 18#64) ↦₈ b18) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 19#64) ↦₈ b19) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 20#64) ↦₈ b20) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 21#64) ↦₈ b21) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Pad s.sp d j ∗
       ((s.sp + 2784#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (atIndex d i j)) ∗
       ((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) ↦₈ z0) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 1#64) ↦₈ z1) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 2#64) ↦₈ z2) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 3#64) ↦₈ z3) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 4#64) ↦₈ z4) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 5#64) ↦₈ z5) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 6#64) ↦₈ z6) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 7#64) ↦₈ z7) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 8#64) ↦₈ z8) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 9#64) ↦₈ z9) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 10#64) ↦₈ z10) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 11#64) ↦₈ z11) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 12#64) ↦₈ z12) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 13#64) ↦₈ z13) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 14#64) ↦₈ z14) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 15#64) ↦₈ z15) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 16#64) ↦₈ z16) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 17#64) ↦₈ z17) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 18#64) ↦₈ z18) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 19#64) ↦₈ z19) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 20#64) ↦₈ z20) ∗
       (((s.sp + 544#64 + BitVec.ofNat 64 (64*i)) + 21#64) ↦₈ z21) ∗ F) post := by
  have hcode := fpk16_hasCode
  obtain ⟨x19, x20, x21, x23, x24, x25, x27, x29⟩ := r
  have hrng := auth_range d i j g hi hj (left := 16) (by decide)
  have hl := g.sl
  have safe : (BitVec.ofNat 64 d.sig.length).ule
      (BitVec.ofNat 64 (d.start 16 i+31+16*j)) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat,decide_eq_false_iff_not];omega
  simp only [Pad] at next ⊢
  wp_sym_steps 3
  have odd : BitVec.ofNat 32 (atIndex d i j) &&& 1#32 = 0#32 ↔ ¬ atIndex d i j % 2 = 1 := by
    have bl := atIndex_bound d i j g hi
    rw [← BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : atIndex d i j < 2^32)]
    change atIndex d i j &&& 1 = 0 ↔ _
    rw [Nat.and_one_is_mod]; omega
  have eq1 : s.sp + 3064#64 + BitVec.ofNat 64 (16*i) = s.sp + BitVec.ofNat 64 (3064+16*i) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have eq2 : d.sigp + BitVec.ofNat 64 (d.start 16 i + 31 + 16*j) - 15#64 =
      d.sigp + BitVec.ofNat 64 (d.start 16 i+16+16*j) := by
    rw [show d.start 16 i+31+16*j = (d.start 16 i+16+16*j)+15 by omega,BitVec.ofNat_add,← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  have hidx := atIndex_bound d i (j+1) g hi
  wp_sym_steps 60
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  · exact get0 _
  · exact get1 _
  · exact get2 _
  · exact get3 _
  · exact get0 _
  · exact get1 _
  · exact get2 _
  · exact get3 _
  · simp only [shrIndex d i j g hi, Vec.rvbe,
      BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
    clear hcode hpc hrun hal next x19 x20 x21 x23 x24 x25 x27 x29 tree safe hl hrng g hj hi odd eq1 eq2 hidx
    generalize (BitVec.ofNat 32 (atIndex d i (j+1))) = w
    simp only [List.foldl_cons, List.foldl_nil, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append,Nat.reduceMul]
    simp only [be32]; bv_slice
  · simp only [shrIndex d i j g hi, Vec.rvbe,
      BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
    clear hcode hpc hrun hal next x19 x20 x21 x23 x24 x25 x27 x29 tree safe hl hrng g hj hi odd eq1 eq2 hidx
    generalize (BitVec.ofNat 32 (atIndex d i (j+1))) = w
    simp only [List.foldl_cons, List.foldl_nil, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append,Nat.reduceMul]
    simp (config := {decide := true}) only [evalSimdDupScalar,getSimdLane,ite_true,ite_false,BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceShiftRight, Nat.reduceMul]
    try simp only [show (1#128 <<< 16) - 1#128 = 65535#128 from by decide]
    simp only [be32]; bv_slice
  · simp only [shrIndex d i j g hi, Vec.rvbe,
      BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
    clear hcode hpc hrun hal next x19 x20 x21 x23 x24 x25 x27 x29 tree safe hl hrng g hj hi odd eq1 eq2 hidx
    generalize (BitVec.ofNat 32 (atIndex d i (j+1))) = w
    simp only [List.foldl_cons, List.foldl_nil, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append,Nat.reduceMul]
    simp (config := {decide := true}) only [evalSimdDupScalar,getSimdLane,ite_true,ite_false,BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceShiftRight, Nat.reduceMul]
    try simp only [show (1#128 <<< 16) - 1#128 = 65535#128 from by decide]
    simp only [be32]; bv_slice
  · simp only [shrIndex d i j g hi, Vec.rvbe,
      BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
    clear hcode hpc hrun hal next x19 x20 x21 x23 x24 x25 x27 x29 tree safe hl hrng g hj hi odd eq1 eq2 hidx
    generalize (BitVec.ofNat 32 (atIndex d i (j+1))) = w
    simp only [List.foldl_cons, List.foldl_nil, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append,Nat.reduceMul]
    simp (config := {decide := true}) only [evalSimdDupScalar,getSimdLane,ite_true,ite_false,BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceShiftRight, Nat.reduceMul]
    try simp only [show (1#128 <<< 16) - 1#128 = 65535#128 from by decide]
    simp only [be32]; bv_slice
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm,odd,eq1,eq2] <;> split <;> split <;> first | rfl | omega
  · simp [wp_norm]
  · simp [wp_norm,odd,eq1,eq2] <;> split <;> split <;> first | rfl | omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl | simp [shrIndex d i j g hi,Shake.Fpk24.w64_of32 _ (by omega : atIndex d i (j+1) < 2^32)]
  · simp [wp_norm]

end Path

end Harness.Sha2.Fpk16
