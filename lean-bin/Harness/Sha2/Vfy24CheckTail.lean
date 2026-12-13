import Harness.Sha2.Vfy24Code
import Harness.Sha2.Vfy24Recover
import Harness.Sha2.Xpk24Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Fpk24Ok
import Harness.Sha2.Kg24Ok
import Harness.Sha2.SeedCtx24Ok
import Harness.Shake.Vfy24Blk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)

open Harness.Shake.Vfy16 (subN ult_false w32_of w64_of32)

theorem checkTail (s : State) (p : _root_.Spec.Params) (v : Profile p) (dp : BitVec 64) (t l : Nat) (z : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233a90#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.k)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 p.a)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 p.forsSigBytes)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 l)
    (x26 : s.readReg64 (.gpr 26#5) = 18446744073709551615#64 <<< ((BitVec.ofNat 64 p.hp).toNat % 64))
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (p.forsSigBytes+24))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.sigBytes)
    (next : ∀ u : State, u.pc = 0x21e00c#64 → u.status = .Running → u.spAligned = true → u.sp = s.sp →
      u.readReg64 .lr = 0x233ad0#64 →
      u.readReg64 (.gpr 0#5) = (s.sp + 256#64) →
      u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 p.a →
      u.readReg64 (.gpr 2#5) = BitVec.ofNat 64 p.k →
      u.readReg64 (.gpr 3#5) = 0x124468a#64 →
      u.readReg64 (.gpr 4#5) = BitVec.ofNat 64 p.forsSigBytes →
      u.readReg64 (.gpr 5#5) = dp →
      u.readReg64 (.gpr 6#5) = BitVec.ofNat 64 p.mdBytes →
      u.readReg64 (.gpr 7#5) = (s.sp + 136#64) →
      u.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp →
      u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes →
      u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 p.forsSigBytes →
      u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t →
      u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 l →
      u.readReg64 (.gpr 26#5) = 18446744073709551615#64 <<< ((BitVec.ofNat 64 p.hp).toNat % 64) →
      u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d →
      u.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (p.sigBytes-(p.forsSigBytes+24)) → calleeSavedVRegs u = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target u
      (((s.sp + 16#64) ↦₆₄ dp) ∗
       ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 p.mdBytes) ∗
       (s.sp ↦₆₄ (s.sp + 104#64)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ dp) ∗
       ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 p.mdBytes) ∗
       (s.sp ↦₆₄ z) ∗ F) post := by
  have hcode := vfy24_hasCode
  have full := sigSmall p v
  have form0 := form p v
  have ha := v.valid.a_le
  have hk := v.valid.k_le
  have fit : p.forsSigBytes+24 ≤ p.sigBytes := by omega
  clear form0
  wp_sym_steps 3
  rw [Shake.Vfy24.hi_false24 p.forsSigBytes (by omega)]
  simp only [Bool.false_eq_true,ite_false]
  wp_sym_steps 2
  rw [ult_false p.sigBytes (p.forsSigBytes+24) (by omega) (by omega) fit]
  simp only [Bool.false_eq_true,ite_false]
  wp_sym_steps 11
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  all_goals simp only [wp_norm,w32_of p.a (by omega),w32_of p.k (by omega),
    w64_of32 p.a (by omega),w64_of32 p.k (by omega),subN p.sigBytes (p.forsSigBytes+24) fit (by omega)]
    <;> first | assumption | rfl | simp [wp_norm] | bv_omega

end Harness.Sha2.Vfy24
