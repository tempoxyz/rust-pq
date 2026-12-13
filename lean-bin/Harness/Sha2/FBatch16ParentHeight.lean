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

theorem shiftByDifference (i z h a : Nat) (hu : h < z) (hz : z ≤ 7)
    (base : a = i*2^(z-(h+1))) (bound : a < 2^32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 i <<< ((BitVec.ofNat 32 z - BitVec.ofNat 32 (h+1)).toNat % 32)) =
      BitVec.ofNat 64 a := by
  have sub : BitVec.ofNat 32 z - BitVec.ofNat 32 (h+1) = BitVec.ofNat 32 (z-(h+1)) := by
    have e : BitVec.ofNat 32 z = BitVec.ofNat 32 (z-(h+1)) + BitVec.ofNat 32 (h+1) := by
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel hu]
    rw [e,BitVec.add_sub_cancel]
  rw [sub,norm _ (by omega),Nat.mod_eq_of_lt (by omega : z-(h+1) < 32)]
  have v : BitVec.ofNat 32 i <<< (z-(h+1)) = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,base,Nat.mod_mul_mod]
  rw [v,Shake.Fpk24.w64_of32 a bound]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 30000000 in
theorem setup (s : State) (i h a m z : Nat) (hu : h < z) (hz : z ≤ 7) (pos : 0 < m) (hm : m ≤ 64) (lim : a+m < 2^32) (base : a = i*2^(z-(h+1)))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bb34#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 8432#64))
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2*m))
    (x22 : s.readReg64 (.gpr 22#5) = 3#64)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z)
    (x26 : s.readReg64 (.gpr 26#5) = (s.sp + 8944#64))
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (h+1))
    (x29 : s.readReg64 (.gpr 29#5) = 176#64)
    (next : ∀ t : State, t.pc = 0x21bb78#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Inner t a m 0 → calleeSavedVRegs t = calleeSavedVRegs s → t.readVReg128 0#5 = 0#64 ++ (((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 24 16) ++ ((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 16 16) ++ ((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 8 16) ++ ((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 0 16)) →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ (s.sp + 9472#64)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 224#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 232#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ (s.sp + 9472#64)) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 224#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 232#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       memRegion (s.sp + 52#64) 4 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (2*m)) ∗ F) post := by
  have hcode := fBatch16_hasCode
  have halve : BitVec.ofNat 64 (2*m) >>> 1 = BitVec.ofNat 64 m := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,Nat.reducePow];omega
  have nz : BitVec.ofNat 64 m ≠ 0#64 := by
    intro e;have := congrArg BitVec.toNat e;simp only [BitVec.toNat_ofNat] at this;omega
  have step := shiftByDifference i z h a hu hz base (by omega)
  have lo := Shake.Fpk24.w32_of (h+1) (by omega)
  have w := Shake.Fpk24.w32_of z (by omega)
  have times : BitVec.ofNat 64 m <<< 6 = BitVec.ofNat 64 (64*m) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat];omega
  simp only [memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z52 => ?_
  wp_sym_steps 2
  try simp only [nz,beq_iff_eq,ite_false]
  wp_sym_steps 15
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]
    try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm,Shake.Fpk16.sw_ze,step,times,Nat.add_zero,Nat.mul_zero] <;>
      first | assumption | rfl
  · simp [wp_norm]
  · simp (config := { decide := true }) only [rv_w,rv_r64,rv_pc,rv_mem,ite_true,ite_false]
    try simp only [Vec.rvbe]
    try simp only [List.foldl_cons,List.foldl_nil,List.range_succ,List.range_zero,List.nil_append,List.cons_append,Nat.reduceMul]
    clear hpc hrun hal hcode next x19 x21 x22 x23 x26 x27 x29 nz hm hu hz base lo w step halve times lim pos
    bv_slice

end Reduce

end Harness.Sha2.FBatch16
