import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32Read
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem prepare (s : State) (d : Info) (p : BitVec 64) (j ti : Nat) (l r : Parts) (hms : MemsetOk)
    (hOut : (s.sp + 9472#64) + (BitVec.ofNat 64 j <<< 6) = p) (hOr : p ||| 2#64 = p + 2#64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2298b8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 ti) (hmem : s.readReg64 (.gpr 16#5) = (s.sp + 9472#64))
    (wk : Work s d j)
    (next : ∀ t : State, t.pc = 0x2299e8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Duo t d p j ti l r → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 r.hi) ∗
       ((s.sp + 184#64) ↦₆₄ r.m2) ∗
       ((s.sp + 14336#64) ↦ₛ List.replicate 512 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 14336#64) 512 ∗ F) post := by
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z184 => ?_
  refine SepWP.exists_elim fun z176 => ?_
  refine C512.pre_eq ?_ (readNodes s d p j ti l r z176 z184
    hOut hOr (memRegion (s.sp + 14336#64) 512 ∗ F) target post hpc hrun hal x8 hmem wk ?_)
  · try frame_perm
  intro u v176 v184 up ur ua us ul u0 u1 u2 ru cu e1 e2
  subst v176 v184
  refine C512.pre_eq ?_ (call_memset hms u (s.sp + 14336#64) 0#8 512 (by decide)
    ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 r.hi) ∗
       ((s.sp + 184#64) ↦₆₄ r.m2) ∗ F) 0x2299e8#64 target post up ur ua ul u0
    (by simp [State.readReg32,u1]) u2 ?_)
  · frame_perm
  intro t tp tr ta ts ct _
  refine C512.pre_eq ?_ (next t tp tr ta (ts.trans us) ?_ ((KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2.trans cu))
  · frame_perm
  obtain ⟨u29, u20, u24, u22, u19, u23, u21, u28, u26, u27, u25⟩ := ru
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ct.2.2.2.2.2.2.2.2.2.2.1];exact u29
  · rw [ct.2.1,ts];exact u20
  · rw [ct.2.2.2.2.2.1,ts];exact u24
  · rw [ct.2.2.2.1];exact u22
  · rw [ct.1];exact u19
  · rw [ct.2.2.2.2.1];exact u23
  · rw [ct.2.2.1];exact u21
  · rw [ct.2.2.2.2.2.2.2.2.2.1];exact u28
  · rw [ct.2.2.2.2.2.2.2.1];exact u26
  · rw [ct.2.2.2.2.2.2.2.2.1];exact u27
  · rw [ct.2.2.2.2.2.2.1];exact u25

end Reduce

end Harness.Sha2.FBatch32
