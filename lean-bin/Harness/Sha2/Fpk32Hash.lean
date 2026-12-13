import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Pair
import Harness.Sha2.Fpk32Core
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

set_option maxHeartbeats 16000000 in
theorem clearPair (s : State) (hms : MemsetOk) (out : BitVec 64) (ti : Nat) (l r : Parts)
    (ht : ti < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2253b0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (rs : Pair s out ti l r)
    (next : ∀ t : State, t.pc = 0x2253d0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Mix t out ti l r → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4656#64) ↦ₛ List.replicate 512 0#8) ∗
       ((s.sp + 240#64) ↦₃₂ BitVec.ofNat 32 (ti/2)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 4656#64) 512 ∗
       memRegion (s.sp + 240#64) 4 ∗ F) post := by
  simp only [memRegion_four,sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z => ?_
  refine C512.pre_eq ?_ (setupPair s out ti l r z ht (memRegion (s.sp + 4656#64) 512 ∗ F) target post hpc hrun hal rs ?_)
  · frame_perm
  intro u up ur ua us ul u0 u1 u2 ru cu
  refine C512.pre_eq ?_ (call_memset hms u (s.sp + 4656#64) 0#8 512 (by decide)
    (((s.sp + 240#64) ↦₃₂ BitVec.ofNat 32 (ti/2)) ∗ F) 0x2253d0#64 target post up ur ua ul u0 ?_ u2 ?_)
  · frame_perm
  · simp [wp_norm,u1]
  intro t tp tr ta ts ct _
  obtain ⟨u20, u22, u26, u29, u19, u24, u28, u21, u25, u27, u23⟩ := ru
  refine next t tp tr ta (ts.trans us) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ((KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2.trans cu)
  · rw [ct.2.1];exact u20
  · rw [ct.2.2.2.1,ts];exact u22
  · rw [ct.2.2.2.2.2.2.2.1,ts];exact u26
  · rw [ct.2.2.2.2.2.2.2.2.2.2.1];exact u29
  · rw [ct.1];exact u19
  · rw [ct.2.2.2.2.2.1];exact u24
  · rw [ct.2.2.2.2.2.2.2.2.2.1];exact u28
  · rw [ct.2.2.1];exact u21
  · rw [ct.2.2.2.2.2.2.1];exact u25
  · rw [ct.2.2.2.2.2.2.2.2.1];exact u27
  · rw [ct.2.2.2.2.1];exact u23

set_option maxHeartbeats 32000000 in
theorem hashLane (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (out : BitVec 64) (i j ti : Nat) (l r : Parts)
    (g : Good d 32) (hi : i < d.k) (ht : ti < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2253b0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (rs : Pair s out ti l r)
    (next : ∀ t : State, t.pc = (if i+1 = d.k then 0x2256c0#64 else 0x22510c#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Rise t d (i+1) j → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       ((s.sp + 64#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 168#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 176#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 208#64) ↦₆₄ r.m1) ∗
       ((s.sp + 216#64) ↦₆₄ r.m2) ∗
       ((s.sp + 224#64) ↦₆₄ r.hi.setWidth 64) ∗
       ((s.sp + 240#64) ↦₃₂ BitVec.ofNat 32 (ti/2)) ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 640 ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (ti/2)) ∗
       (out ↦ₛ truncH (Spec.SHA512.compress (seedSt512 d.pk) (payloadBlock d j ti l r))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       ((s.sp + 64#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 168#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 176#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 208#64) ↦₆₄ r.m1) ∗
       ((s.sp + 216#64) ↦₆₄ r.m2) ∗
       ((s.sp + 224#64) ↦₆₄ r.hi.setWidth 64) ∗
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 640 ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (ti)) ∗
       memRegion out 32 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 4528#64)) (n := 128) (k := 512) (b' := (s.sp + 4656#64)) rfl
    (by rw [BitVec.add_assoc];rfl) (by decide)]
  refine C512.pre_eq ?_ (clearPair s hms out ti l r ht
    (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 128 ∗
       ((s.sp + 64#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 168#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 176#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 208#64) ↦₆₄ r.m1) ∗
       ((s.sp + 216#64) ↦₆₄ r.m2) ∗
       ((s.sp + 224#64) ↦₆₄ r.hi.setWidth 64) ∗
       ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (ti)) ∗
       memRegion out 32 ∗
       F) target post hpc hrun hal rs ?_)
  · frame_perm
  intro u up ur ua us ru cu
  refine C512.pre_eq ?_ (populate u d out j ti l r ht
    (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 3888#64) 640 ∗
       ((s.sp + 4656#64) ↦ₛ List.replicate 512 0#8) ∗
       ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       ((s.sp + 240#64) ↦₃₂ BitVec.ofNat 32 (ti/2)) ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (ti)) ∗
       memRegion out 32 ∗
       F) target post up ur ua ru ?_)
  · rw [us];frame_perm
  intro v vp vr va vs rv v8 cv
  refine C512.pre_eq ?_ (runBlock v d hmc out i (payloadBlock d j ti l r) j ti g hi
    (((s.sp + 64#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 168#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 176#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 208#64) ↦₆₄ r.m1) ∗
       ((s.sp + 216#64) ↦₆₄ r.m2) ∗
       ((s.sp + 224#64) ↦₆₄ r.hi.setWidth 64) ∗
       F) target post vp vr va v8 rv ?_)
  · rw [vs,us];frame_perm
  intro t tp tr ta ts rt ct
  refine C512.pre_eq ?_ (next t tp tr ta (ts.trans (vs.trans us)) rt (ct.trans (cv.trans cu)))
  rw [vs,us];frame_perm

end Harness.Sha2.Fpk32
