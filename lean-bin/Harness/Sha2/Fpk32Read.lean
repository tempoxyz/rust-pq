import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Pair
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk32Wide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.Forest Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

def Duo (s : State) (out : BitVec 64) (ti : Nat) (a b : Parts) : Prop :=
  s.readReg64 (.gpr 20#5) = 0x200808#64 ∧
  s.readReg64 (.gpr 22#5) = (s.sp + 3888#64) ∧
  s.readReg64 (.gpr 26#5) = (s.sp + 4528#64) ∧
  s.readReg64 (.gpr 29#5) = out ∧
  s.readReg64 (.gpr 11#5) = (BitVec.ofNat 32 (ti)).setWidth 64 ∧
  s.readReg64 (.gpr 7#5) = (a.lo.setWidth 64) ∧
  s.readReg64 (.gpr 24#5) = a.m0 ∧
  s.readReg64 (.gpr 28#5) = a.m1 ∧
  s.readReg64 (.gpr 21#5) = a.m2 ∧
  s.readReg64 (.gpr 8#5) = (a.hi.setWidth 64) ∧
  s.readReg64 (.gpr 10#5) = (b.lo.setWidth 64) ∧
  s.readReg64 (.gpr 9#5) = b.m0 ∧
  s.readReg64 (.gpr 15#5) = b.m1 ∧
  s.readReg64 (.gpr 13#5) = b.m2 ∧
  s.readReg64 (.gpr 14#5) = (b.hi.setWidth 64)

def Access (s : State) (i : Nat) (src : BitVec 64) : Prop :=
  s.readReg64 (.gpr 20#5) = 0x200808#64 ∧
  s.readReg64 (.gpr 22#5) = (s.sp + 3888#64) ∧
  s.readReg64 (.gpr 26#5) = (s.sp + 4528#64) ∧
  s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 i ∧
  s.readReg64 (.gpr 6#5) = (s.sp + 2488#64) ∧
  s.readReg64 (.gpr 8#5) = src

set_option maxRecDepth 24000 in
set_option maxHeartbeats 76000000 in
theorem readPair (s : State) (out src : BitVec 64) (i ti : Nat) (a b : Parts)
    (hi : i < 35) (hOut : (s.sp + 2768#64) + (BitVec.ofNat 64 i <<< 5) = out) (hOr : out ||| 2#64 = out + 2#64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x225138#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Access s i src)
    (next : ∀ t : State, t.pc = 0x225370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Duo t out ti a b → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((src ↦ₛ a.bytes) ∗
       (out ↦ₛ b.bytes) ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (ti)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((src ↦ₛ a.bytes) ∗
       (out ↦ₛ b.bytes) ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (ti)) ∗ F) post := by
  have hcode := fpk32_hasCode
  obtain ⟨x20, x22, x26, x19, x6, x8⟩ := r
  rw [← Shake.Fpk24.shl2 i (by omega)] at next ⊢
  simp only [Parts.bytes,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,sepConj_assoc,BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 142
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption |
      (clear next hpc hrun hal hOut hOr hcode hi x20 x22 x26 x19 x6 x8; bv_slice)
  · simp [wp_norm]

end Harness.Sha2.Fpk32
