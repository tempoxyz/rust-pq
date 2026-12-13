import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch24Read
import Harness.Sha2.Fpk24View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg24 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk24 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem prepare (s : State) (d : Info) (p : BitVec 64) (j ti : Nat) (l r : Parts) (hms : MemsetOk)
    (hOut : (s.sp + 9440#64) + (BitVec.ofNat 64 j * 48#64) = p)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222a70#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 ti) (hmem : s.readReg64 (.gpr 15#5) = (s.sp + 9440#64))
    (wk : Work s d j)
    (next : ∀ t : State, t.pc = 0x222b0c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Duo t d p j ti l r → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗
       ((s.sp + 13280#64) ↦ₛ List.replicate 512 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗
       memRegion (s.sp + 13280#64) 512 ∗ F) post := by

  refine C512.pre_eq ?_ (readNodes s d p j ti l r
    hOut  (memRegion (s.sp + 13280#64) 512 ∗ F) target post hpc hrun hal x8 hmem wk ?_)
  · try frame_perm
  intro u  up ur ua us ul u0 u1 u2 ru cu

  refine C512.pre_eq ?_ (call_memset hms u (s.sp + 13280#64) 0#8 512 (by decide)
    ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗ F) 0x222b0c#64 target post up ur ua ul u0
    (by simp [State.readReg32,u1]) u2 ?_)
  · frame_perm
  intro t tp tr ta ts ct _
  refine C512.pre_eq ?_ (next t tp tr ta (ts.trans us) ?_ ((KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2.trans cu))
  · frame_perm
  obtain ⟨u29, u25, u23, u27, u19, u28, u26, u24, u20, u21, u22⟩ := ru
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ct.2.2.2.2.2.2.2.2.2.2.1];exact u29
  · rw [ct.2.2.2.2.2.2.1,ts];exact u25
  · rw [ct.2.2.2.2.1,ts];exact u23
  · rw [ct.2.2.2.2.2.2.2.2.1];exact u27
  · rw [ct.1];exact u19
  · rw [ct.2.2.2.2.2.2.2.2.2.1];exact u28
  · rw [ct.2.2.2.2.2.2.2.1];exact u26
  · rw [ct.2.2.2.2.2.1];exact u24
  · rw [ct.2.1];exact u20
  · rw [ct.2.2.1];exact u21
  · rw [ct.2.2.2.1];exact u22

end Reduce

end Harness.Sha2.FBatch24
