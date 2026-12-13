import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Hash
import Harness.Sha2.Fpk32Select
import Harness.Sha2.Fpk32View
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
theorem choose (s : State) (out : BitVec 64) (ti : Nat) (a b : Parts)
    (ht : ti < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x225370#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Duo s out ti a b)
    (next : ∀ t : State, t.pc = 0x2253b0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Pair t out ti (if ti%2=1 then a else b) (if ti%2=1 then b else a) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 208#64) ↦₆₄ (if ti%2=1 then b else a).m1) ∗
       ((s.sp + 216#64) ↦₆₄ (if ti%2=1 then b else a).m2) ∗
       ((s.sp + 224#64) ↦₆₄ (if ti%2=1 then b else a).hi.setWidth 64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗ F) post := by
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z224 => ?_
  refine SepWP.exists_elim fun z216 => ?_
  refine SepWP.exists_elim fun z208 => ?_
  refine testIndex s out ti a b z208 z216 z224 ht F target post hpc hrun hal r ?_
  intro u up ur ua us ru cu
  by_cases h : ti%2=1
  · simp only [h, ↓reduceIte] at up next
    refine C512.pre_eq ?_ (takeOdd u out ti a b z208 z216 z224 F target post up ur ua ru ?_)
    · rw [us]
    intro t tp tr ta ts rt ct
    rw [us]
    exact next t tp tr ta (ts.trans us) rt (ct.trans cu)
  · simp only [h, ↓reduceIte] at up next
    refine C512.pre_eq ?_ (takeEven u out ti a b z208 z216 z224 F target post up ur ua ru ?_)
    · rw [us]
    intro t tp tr ta ts rt ct
    rw [us]
    exact next t tp tr ta (ts.trans us) rt (ct.trans cu)

set_option maxHeartbeats 16000000 in
theorem reorder (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (out : BitVec 64) (i j ti : Nat) (a b : Parts)
    (g : Good d 32) (hi : i < d.k) (ht : ti < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x225370#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Duo s out ti a b)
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
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 640 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (ti/2)) ∗
       (out ↦ₛ Xpk32.up d.pk d.layer d.tree d.typ d.kp j ti b.bytes a.bytes) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       ((s.sp + 64#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 168#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 176#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (j+1))) ∗
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 640 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (ti)) ∗
       memRegion out 32 ∗ F) post := by
  refine C512.pre_eq ?_ (choose s out ti a b ht (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       ((s.sp + 64#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 168#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 176#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (j+1))) ∗
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 640 ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (ti)) ∗
       memRegion out 32 ∗
       F)
    target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ru cu
  refine C512.pre_eq ?_ (hashLane u d hms hmc out i j ti (if ti%2=1 then a else b) (if ti%2=1 then b else a) g hi ht F
    target post up ur ua ru ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts rt ct
  have conv : truncH (Spec.SHA512.compress (seedSt512 d.pk) (payloadBlock d j ti (if ti%2=1 then a else b) (if ti%2=1 then b else a))) = Xpk32.up d.pk d.layer d.tree d.typ d.kp j ti b.bytes a.bytes := by
    simp only [Xpk32.up,payloadBlock]
    split <;> rfl
  rw [us,conv]
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu))
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 208#64) ((if ti%2=1 then b else a).m1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 216#64) ((if ti%2=1 then b else a).m2)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 224#64) ((if ti%2=1 then b else a).hi.setWidth 64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 240#64) (BitVec.ofNat 32 (ti/2))) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxHeartbeats 16000000 in
theorem process (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (out src : BitVec 64) (i j ti : Nat) (auth nd : List (BitVec 8))
    (g : Good d 32) (hi : i < d.k) (ht : ti < 2^32)
    (ha : auth.length = 32) (hb : nd.length = 32) (hs : out = (s.sp + 2768#64 + BitVec.ofNat 64 (32*i)))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x225138#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Access s i src)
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
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 640 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (ti/2)) ∗
       (src ↦ₛ auth) ∗
       (out ↦ₛ Xpk32.up d.pk d.layer d.tree d.typ d.kp j ti nd auth) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       ((s.sp + 64#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 168#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 176#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (j+1))) ∗
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 640 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*i)) ↦₃₂ BitVec.ofNat 32 (ti)) ∗
       (src ↦ₛ auth) ∗
       (out ↦ₛ nd) ∗ F) post := by
  obtain ⟨a,rfl⟩ := parts_of auth ha
  obtain ⟨b,rfl⟩ := parts_of nd hb
  have hk := g.km
  refine C512.pre_eq ?_ (readPair s out src i ti a b (by omega)
    ((visit_address s i).trans hs.symm) (by rw [hs];exact visit_aligned s hal i)
    (Spilled s.sp d ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       ((s.sp + 64#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 168#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (j+1))) ∗
       ((s.sp + 176#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (j+1))) ∗
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 640 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       F) target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ru cu
  refine SepWP.weaken_pre ?_ (reorder u d hms hmc out i j ti a b g hi ht
    ((src ↦ₛ a.bytes) ∗
       F) target post up ur ua ru ?_)
  · rw [us]
    refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := out) hb) ?_
    exact Entails.of_eq (by frame_perm)
  intro t tp tr ta ts rt ct
  refine C512.pre_eq ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu))
  rw [us];frame_perm

end Harness.Sha2.Fpk32
