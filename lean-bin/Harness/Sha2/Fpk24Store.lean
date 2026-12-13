import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Payload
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

def Mix (s : State) (out : BitVec 64) (ti : Nat) (l r : Parts) : Prop :=
  s.readReg64 (.gpr 24#5) = 0x200808#64 ∧
  s.readReg64 (.gpr 22#5) = (s.sp + 3600#64) ∧
  s.readReg64 (.gpr 26#5) = (s.sp + 4240#64) ∧
  s.readReg64 (.gpr 25#5) = out ∧
  s.readReg64 (.gpr 29#5) = l.lo.setWidth 64 ∧
  s.readReg64 (.gpr 20#5) = l.m0 ∧
  s.readReg64 (.gpr 27#5) = l.m1 ∧
  s.readReg64 (.gpr 19#5) = middleWord l r ∧
  s.readReg64 (.gpr 23#5) = r.m0 ∧
  s.readReg64 (.gpr 21#5) = r.m1 ∧
  s.readReg64 (.gpr 28#5) = (be32 (BitVec.ofNat 32 (ti/2))).setWidth 64

private theorem packParent (t : BitVec 31) (h : BitVec 32) (u : BitVec 16) :
    rev64 ((BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (be32 (t.setWidth 32)) &&& 18446462603027742720#64)) &&& 4294967295#64) <<< 16 ||| BitVec.setWidth 64 u <<< 48 ||| (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (be32 (t.setWidth 32)) <<< 16)) &&& 18374686483949813760#64)) ||| BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (be32 (t.setWidth 32)) <<< 16)) &&& 35747322050576384#64)) ||| hiHeight h))  = rev64 (hiHeight h ||| (be32 (t.setWidth 32)).setWidth 64 <<< 16 ||| u.setWidth 64 <<< 48) := by
  apply congrArg rev64
  unfold hiHeight be32
  bv_slice

set_option maxHeartbeats 32000000 in
theorem putWords (s : State) (d : Args) (out : BitVec 64) (j ti : Nat) (l r : Parts)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 64)
    (ht : ti < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e584#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (rs : Mix s out ti l r)
    (next : ∀ t : State, t.pc = 0x21e614#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Work t out → t.readReg64 (.gpr 8#5) = 0#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      ∀ z2 : BitVec 64, z2 = thirdWord (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (ti/2)) l →
      SepWP Harness.Text.textProg target t
      (((s.sp + 64#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 176#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 184#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 216#64) ↦₆₄ r.hi.setWidth 64) ∗
       ((s.sp + 4240#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 4248#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 4256#64) ↦₆₄ z2) ∗
       ((s.sp + 4264#64) ↦₆₄ rev64 l.m0) ∗
       ((s.sp + 4272#64) ↦₆₄ rev64 l.m1) ∗
       ((s.sp + 4280#64) ↦₆₄ rev64 (middleWord l r)) ∗
       ((s.sp + 4288#64) ↦₆₄ rev64 r.m0) ∗
       ((s.sp + 4296#64) ↦₆₄ rev64 r.m1) ∗
       ((s.sp + 4304#64) ↦₆₄ lastWord r) ∗
       ((s.sp + 4312#64) ↦₆₄ 0#64) ∗
       ((s.sp + 4320#64) ↦₆₄ 0#64) ∗
       ((s.sp + 4328#64) ↦₆₄ 0#64) ∗
       ((s.sp + 4336#64) ↦₆₄ 0#64) ∗
       ((s.sp + 4344#64) ↦₆₄ 0#64) ∗
       ((s.sp + 4352#64) ↦₆₄ 0#64) ∗
       ((s.sp + 4360#64) ↦₆₄ 1584#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 64#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 176#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 184#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 216#64) ↦₆₄ r.hi.setWidth 64) ∗
       ((s.sp + 4240#64) ↦₆₄ w0) ∗
       ((s.sp + 4248#64) ↦₆₄ w1) ∗
       ((s.sp + 4256#64) ↦₆₄ w2) ∗
       ((s.sp + 4264#64) ↦₆₄ w3) ∗
       ((s.sp + 4272#64) ↦₆₄ w4) ∗
       ((s.sp + 4280#64) ↦₆₄ w5) ∗
       ((s.sp + 4288#64) ↦₆₄ w6) ∗
       ((s.sp + 4296#64) ↦₆₄ w7) ∗
       ((s.sp + 4304#64) ↦₆₄ w8) ∗
       ((s.sp + 4312#64) ↦₆₄ w9) ∗
       ((s.sp + 4320#64) ↦₆₄ w10) ∗
       ((s.sp + 4328#64) ↦₆₄ w11) ∗
       ((s.sp + 4336#64) ↦₆₄ w12) ∗
       ((s.sp + 4344#64) ↦₆₄ w13) ∗
       ((s.sp + 4352#64) ↦₆₄ w14) ∗
       ((s.sp + 4360#64) ↦₆₄ w15) ∗ F) post := by
  have hcode := fpk24_hasCode
  obtain ⟨x24, x22, x26, x25, x29, x20, x27, x19, x23, x21, x28⟩ := rs
  wp_sym_steps 36
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> assumption
  · simp [wp_norm]
  · simp [wp_norm]
  · have small : BitVec.ofNat 32 (ti/2) = (BitVec.ofNat 31 (ti/2)).setWidth 32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
    rw [small]
    exact packParent (BitVec.ofNat 31 (ti/2)) (BitVec.ofNat 32 (j+1)) l.lo

end Harness.Sha2.Fpk24
