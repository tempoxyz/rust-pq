import Harness.Sha2.Vfy24Code
import Harness.Sha2.Vfy24Seed
import Harness.Sha2.Xpk24Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Fpk24Ok
import Harness.Sha2.Kg24Ok
import Harness.Sha2.SeedCtx24Ok
import Harness.Shake.Vfy24Blk
import Harness.Shake.Params16
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)

open Harness.Shake.Vfy16 (subN ult_false w32_of w64_of32)

open Harness.Shake.Vfy16 (PrmR lsl_lsr mask_eq neg_sh ForsTyp treeB leafB)


set_option maxHeartbeats 24000000 in
theorem mask (s : State) (p : _root_.Spec.Params) (v : Profile p) (T L : Nat)  (z104 z112 : BitVec 64) (z120 z124 z128 : BitVec 32)
    (hT : T < 2^64) (hL : L < 2^64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233a44#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (p.h-p.hp))
    (x9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 T)
    (x11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 L)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.k)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 p.a)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 p.forsSigBytes)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.sigBytes)
    (next : ∀ u : State, u.pc = 0x21d8e4#64 → u.status = .Running → u.spAligned = true → u.sp = s.sp →
      u.readReg64 .lr = 0x233a90#64 →
      u.readReg64 (.gpr 0#5) = (s.sp + 136#64) →
      u.readReg64 (.gpr 1#5) = 0x1244642#64 →
      u.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp →
      u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes →
      u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.k →
      u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 p.a →
      u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 p.forsSigBytes →
      u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (T % 2 ^ (p.h-p.hp)) →
      u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (L % 2 ^ p.hp) →
      u.readReg64 (.gpr 26#5) = 18446744073709551615#64 <<< ((BitVec.ofNat 64 p.hp).toNat % 64) →
      u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (p.forsSigBytes+24) →
      u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d →
      u.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.sigBytes → calleeSavedVRegs u = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target u
      (((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 (T % 2 ^ (p.h-p.hp))) ∗
       ((s.sp + 112#64) ↦₆₄ 0x300000000#64) ∗
       ((s.sp + 120#64) ↦₃₂ BitVec.ofNat 32 (L % 2 ^ p.hp)) ∗
       ((s.sp + 124#64) ↦₃₂ 0#32) ∗
       ((s.sp + 128#64) ↦₃₂ 0#32) ∗
       ForsTyp ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 104#64) ↦₆₄ z104) ∗
       ((s.sp + 112#64) ↦₆₄ z112) ∗
       ((s.sp + 120#64) ↦₃₂ z120) ∗
       ((s.sp + 124#64) ↦₃₂ z124) ∗
       ((s.sp + 128#64) ↦₃₂ z128) ∗
       ForsTyp ∗ F) post := by
  have hcode := vfy24_hasCode
  simp only [ForsTyp] at next ⊢
  have v0 := v.valid
  have hp := v0.hp_pos
  have hp9 := v0.hp_le
  have tr := v0.tree_le
  have hg := Nat.mul_le_mul_right p.hp v0.d_ge
  have heq := v0.h_eq
  have apos : 0 < p.h-p.hp := by omega
  clear heq
  wp_sym_steps 5
  have hlt : L % 2 ^ p.hp < 2 ^ 32 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hLeaf : BitVec.ofNat 64 L &&& ~~~(18446744073709551615#64 <<< ((BitVec.ofNat 64 p.hp).toNat % 64)) = BitVec.ofNat 64 (L % 2 ^ p.hp) := by
    rw [mask_eq p.hp (by omega),Shake.Ht16.leaf_and64 L p.hp hL (by omega)]
  have hsh0 : (BitVec.ofNat 64 (L % 2 ^ p.hp) >>> 32 == 0#64) = true := by
    simp only [beq_iff_eq];apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  simp only [hLeaf, hsh0]
  wp_sym_steps 14
  rw [neg_sh (p.h-p.hp) apos tr, lsl_lsr T (p.h-p.hp) hT apos tr]
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,w32_of _ hlt]
    <;> try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  all_goals simp only [wp_norm] <;> first | rfl | assumption | rw [BitVec.ofNat_add] | bv_omega

end Harness.Sha2.Vfy24
