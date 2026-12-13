import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Populate
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk24Wide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.Forest Harness.Adrs Harness.Sha2.Kg24 Harness.Sha2.ThashVals16
arm64_proof_prelude

def Pair (s : State) (out : BitVec 64) (ti : Nat) (l r : Parts) : Prop :=
  s.readReg64 (.gpr 24#5) = 0x200808#64 ∧
  s.readReg64 (.gpr 22#5) = (s.sp + 3600#64) ∧
  s.readReg64 (.gpr 26#5) = (s.sp + 4240#64) ∧
  s.readReg64 (.gpr 25#5) = out ∧
  s.readReg64 (.gpr 29#5) = l.lo.setWidth 64 ∧
  s.readReg64 (.gpr 20#5) = l.m0 ∧
  s.readReg64 (.gpr 27#5) = l.m1 ∧
  s.readReg64 (.gpr 23#5) = r.m0 ∧
  s.readReg64 (.gpr 21#5) = r.m1 ∧
  s.readReg64 (.gpr 8#5) = l.hi.setWidth 64 ∧
  s.readReg64 (.gpr 11#5) = r.lo.setWidth 64 ∧
  s.readReg64 (.gpr 10#5) = (BitVec.ofNat 32 ti).setWidth 64

set_option maxHeartbeats 16000000 in
theorem setupPair (s : State) (out : BitVec 64) (ti : Nat) (l r : Parts) (z : BitVec 32)
    (ht : ti < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e564#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (rs : Pair s out ti l r)
    (next : ∀ t : State, t.pc = 0x234500#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x21e584#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 4368#64) →
      t.readReg64 (.gpr 1#5) = 0#64 →
      t.readReg64 (.gpr 2#5) = 512#64 →
      Mix t out ti l r → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 232#64) ↦₃₂ BitVec.ofNat 32 (ti/2)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 232#64) ↦₃₂ z) ∗ F) post := by
  have hcode := fpk24_hasCode
  obtain ⟨x24, x22, x26, x25, x29, x20, x27, x23, x21, x8, x11, x10⟩ := rs
  have div : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 ti) >>> 1) = BitVec.ofNat 32 (ti/2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];omega
  wp_sym_steps 8
  refine C512.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try simp only [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm,div] <;> first | assumption | rfl | rw [Vec.rvbe]
  · simp [wp_norm]

end Harness.Sha2.Fpk24
