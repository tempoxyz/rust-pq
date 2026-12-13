import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32WordA
import Harness.Sha2.FBatch32WordB
import Harness.Sha2.FBatch32WordC
import Harness.Sha2.FBatch32WordD
import Harness.Sha2.FBatch32WordE
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 42000000 in
theorem assemble (s : State) (d : Info) (p : BitVec 64) (j h ti : Nat) (l r : Parts) (hOr : p ||| 2#64 = p + 2#64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2299e8#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (rk : Duo s d p j ti l r)
    (next : ∀ t : State, t.pc = 0x229bcc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Work t d j → t.readReg64 (.gpr 8#5) = 0#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 176#64) 80 ∗
       ((s.sp + 14208#64) ↦ₛ enc64 (Spec.SHA512.blockWords (payloadBlock d h ti l r))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 r.hi) ∗
       ((s.sp + 184#64) ↦₆₄ r.m2) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 192#64) 64 ∗
       memRegion (s.sp + 14208#64) 128 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 192#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 200#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 208#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 216#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 224#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 232#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 240#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 14208#64)) (N := 128) (n := 8) (k := 120)
      (b' := (s.sp + 14216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 14216#64)) (N := 120) (n := 8) (k := 112)
      (b' := (s.sp + 14224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 14224#64)) (N := 112) (n := 8) (k := 104)
      (b' := (s.sp + 14232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 14232#64)) (N := 104) (n := 8) (k := 96)
      (b' := (s.sp + 14240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 14240#64)) (N := 96) (n := 8) (k := 88)
      (b' := (s.sp + 14248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 14248#64)) (N := 88) (n := 8) (k := 80)
      (b' := (s.sp + 14256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 14256#64)) (N := 80) (n := 8) (k := 72)
      (b' := (s.sp + 14264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 14264#64)) (N := 72) (n := 8) (k := 64)
      (b' := (s.sp + 14272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 14272#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 14280#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 14280#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 14288#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 14288#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 14296#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 14296#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 14304#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 14304#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 14312#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 14312#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 14320#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 14320#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 14328#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine C512.pre_eq ?_ (step0 s d p j h ti l r hOr
    (((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 r.hi) ∗
       ((s.sp + 184#64) ↦₆₄ r.m2) ∗
       memRegion (s.sp + 200#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 14216#64) 8 ∗
       memRegion (s.sp + 14232#64) 8 ∗
       memRegion (s.sp + 14240#64) 8 ∗
       memRegion (s.sp + 14248#64) 8 ∗
       memRegion (s.sp + 14256#64) 8 ∗
       memRegion (s.sp + 14264#64) 8 ∗
       memRegion (s.sp + 14272#64) 8 ∗
       memRegion (s.sp + 14280#64) 8 ∗
       memRegion (s.sp + 14288#64) 8 ∗
       memRegion (s.sp + 14296#64) 8 ∗
       memRegion (s.sp + 14304#64) 8 ∗
       memRegion (s.sp + 14312#64) 8 ∗
       memRegion (s.sp + 14320#64) 8 ∗
       memRegion (s.sp + 14328#64) 8 ∗ F) target post hpc hrun hal rk ?_)
  · frame_perm
  intro t0 v192 v14208 v14224 pc0 run0 al0 sp0 r0 c0 e192 e14208 e14224
  subst v192 v14208 v14224
  refine C512.pre_eq ?_ (step1 t0 d p j h ti l r
    (((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 r.hi) ∗
       ((s.sp + 184#64) ↦₆₄ r.m2) ∗
       ((s.sp + 14208#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 14224#64) ↦₆₄ thirdWord (BitVec.ofNat 32 (h+1)) (BitVec.ofNat 32 ti) l) ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 14232#64) 8 ∗
       memRegion (s.sp + 14240#64) 8 ∗
       memRegion (s.sp + 14248#64) 8 ∗
       memRegion (s.sp + 14256#64) 8 ∗
       memRegion (s.sp + 14264#64) 8 ∗
       memRegion (s.sp + 14272#64) 8 ∗
       memRegion (s.sp + 14280#64) 8 ∗
       memRegion (s.sp + 14288#64) 8 ∗
       memRegion (s.sp + 14296#64) 8 ∗
       memRegion (s.sp + 14304#64) 8 ∗
       memRegion (s.sp + 14312#64) 8 ∗
       memRegion (s.sp + 14320#64) 8 ∗
       memRegion (s.sp + 14328#64) 8 ∗ F) target post pc0 run0 al0 r0 ?_)
  · rw [sp0];frame_perm
  intro t1 v200 v224 v232 v14216 pc1 run1 al1 sp1 r1 c1 e200 e224 e232 e14216
  subst v200 v224 v232 v14216
  rw [sp0] at sp1 ⊢
  refine C512.pre_eq ?_ (step2 t1 d p j h ti l r
    (((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 r.hi) ∗
       ((s.sp + 184#64) ↦₆₄ r.m2) ∗
       ((s.sp + 192#64) ↦₆₄ l.m0) ∗
       ((s.sp + 200#64) ↦₆₄ l.m1) ∗
       ((s.sp + 14208#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 14216#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 14224#64) ↦₆₄ thirdWord (BitVec.ofNat 32 (h+1)) (BitVec.ofNat 32 ti) l) ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 14264#64) 8 ∗
       memRegion (s.sp + 14272#64) 8 ∗
       memRegion (s.sp + 14280#64) 8 ∗
       memRegion (s.sp + 14288#64) 8 ∗
       memRegion (s.sp + 14296#64) 8 ∗
       memRegion (s.sp + 14304#64) 8 ∗
       memRegion (s.sp + 14312#64) 8 ∗
       memRegion (s.sp + 14320#64) 8 ∗
       memRegion (s.sp + 14328#64) 8 ∗ F) target post pc1 run1 al1 r1 ?_)
  · rw [sp1];frame_perm
  intro t2 v208 v14232 v14240 v14248 v14256 pc2 run2 al2 sp2 r2 c2 e208 e14232 e14240 e14248 e14256
  subst v208 v14232 v14240 v14248 v14256
  rw [sp1] at sp2 ⊢
  refine C512.pre_eq ?_ (step3 t2 d p j h ti l r
    (((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 r.hi) ∗
       ((s.sp + 184#64) ↦₆₄ r.m2) ∗
       ((s.sp + 192#64) ↦₆₄ l.m0) ∗
       ((s.sp + 200#64) ↦₆₄ l.m1) ∗
       ((s.sp + 224#64) ↦₆₄ rev64 l.m0) ∗
       ((s.sp + 232#64) ↦₆₄ rev64 l.m1) ∗
       ((s.sp + 14208#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 14216#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 14224#64) ↦₆₄ thirdWord (BitVec.ofNat 32 (h+1)) (BitVec.ofNat 32 ti) l) ∗
       ((s.sp + 14232#64) ↦₆₄ rev64 l.m0) ∗
       ((s.sp + 14240#64) ↦₆₄ rev64 l.m1) ∗
       ((s.sp + 14248#64) ↦₆₄ rev64 l.m2) ∗
       ((s.sp + 14256#64) ↦₆₄ rev64 (middleWord l r)) ∗
       memRegion (s.sp + 14264#64) 8 ∗
       memRegion (s.sp + 14272#64) 8 ∗
       memRegion (s.sp + 14280#64) 8 ∗
       memRegion (s.sp + 14288#64) 8 ∗
       memRegion (s.sp + 14296#64) 8 ∗
       memRegion (s.sp + 14304#64) 8 ∗
       memRegion (s.sp + 14312#64) 8 ∗
       memRegion (s.sp + 14320#64) 8 ∗
       memRegion (s.sp + 14328#64) 8 ∗ F) target post pc2 run2 al2 r2 ?_)
  · rw [sp2];frame_perm
  intro t3 v216 v240 v248 pc3 run3 al3 sp3 r3 c3 e216 e240 e248
  subst v216 v240 v248
  rw [sp2] at sp3 ⊢
  refine C512.pre_eq ?_ (step4 t3 d p j h ti l r
    (((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 192#64) ↦₆₄ l.m0) ∗
       ((s.sp + 200#64) ↦₆₄ l.m1) ∗
       ((s.sp + 208#64) ↦₆₄ r.m0) ∗
       ((s.sp + 216#64) ↦₆₄ r.m1) ∗
       ((s.sp + 224#64) ↦₆₄ rev64 l.m0) ∗
       ((s.sp + 232#64) ↦₆₄ rev64 l.m1) ∗
       ((s.sp + 14208#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 14216#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 14224#64) ↦₆₄ thirdWord (BitVec.ofNat 32 (h+1)) (BitVec.ofNat 32 ti) l) ∗
       ((s.sp + 14232#64) ↦₆₄ rev64 l.m0) ∗
       ((s.sp + 14240#64) ↦₆₄ rev64 l.m1) ∗
       ((s.sp + 14248#64) ↦₆₄ rev64 l.m2) ∗
       ((s.sp + 14256#64) ↦₆₄ rev64 (middleWord l r)) ∗ F) target post pc3 run3 al3 r3 ?_)
  · rw [sp3];frame_perm
  intro t4 v14264 v14272 v14280 v14288 v14296 v14304 v14312 v14320 v14328 pc4 run4 al4 sp4 r4 zero c4 e14264 e14272 e14280 e14288 e14296 e14304 e14312 e14320 e14328
  subst v14264 v14272 v14280 v14288 v14296 v14304 v14312 v14320 v14328
  rw [sp3] at sp4 ⊢
  refine SepWP.weaken_pre ?_ (next t4 pc4 run4 al4 sp4 r4 zero (c4.trans (c3.trans (c2.trans (c1.trans c0)))))
  rw [encoded,memRegion_split' (b := (s.sp + 176#64)) (N := 80) (n := 8) (k := 72)
      (b' := (s.sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 184#64)) (N := 72) (n := 8) (k := 64)
      (b' := (s.sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 192#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 200#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 208#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 216#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 224#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 232#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 240#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 176#64) (BitVec.setWidth 64 r.hi)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 184#64) (r.m2)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 192#64) (l.m0)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 200#64) (l.m1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 208#64) (r.m0)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 216#64) (r.m1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 224#64) (rev64 l.m0)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 232#64) (rev64 l.m1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 240#64) (rev64 r.m0)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 248#64) (rev64 r.m1)) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem construct (s : State) (d : Info) (p : BitVec 64) (j h ti : Nat) (l r : Parts) (hms : MemsetOk)
    (hOut : (s.sp + 9472#64) + (BitVec.ofNat 64 j <<< 6) = p) (hOr : p ||| 2#64 = p + 2#64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2298b8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 ti) (hmem : s.readReg64 (.gpr 16#5) = (s.sp + 9472#64))
    (wk : Work s d j)
    (next : ∀ t : State, t.pc = 0x229bcc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Work t d j → t.readReg64 (.gpr 8#5) = 0#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 176#64) 80 ∗
       ((s.sp + 14208#64) ↦ₛ enc64 (Spec.SHA512.blockWords (payloadBlock d h ti l r))) ∗
       ((s.sp + 14336#64) ↦ₛ List.replicate 512 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 32#64) ↦ₛ r.bytes) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 176#64) 80 ∗
       memRegion (s.sp + 14208#64) 640 ∗ F) post := by
  refine C512.pre_eq ?_ (prepare s d p j ti l r hms hOut hOr
    (((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 152#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗ memRegion (s.sp + 192#64) 64 ∗ memRegion (s.sp + 14208#64) 128 ∗ F)
    target post hpc hrun hal x8 hmem wk ?_)
  · rw [memRegion_split' (b := (s.sp + 14208#64)) (N := 640) (n := 128) (k := 512)
      (b' := (s.sp + 14336#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide), memRegion_split' (b := (s.sp + 176#64)) (N := 80) (n := 8) (k := 72)
      (b' := (s.sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 184#64)) (N := 72) (n := 8) (k := 64)
      (b' := (s.sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro u up ur ua us ru cu
  refine C512.pre_eq ?_ (assemble u d p j h ti l r hOr
    (((s.sp + 14336#64) ↦ₛ List.replicate 512 0#8) ∗ F) target post up ur ua ru ?_)
  · rw [us];try frame_perm
  intro t tp tr ta ts rt t8 ct
  refine C512.pre_eq ?_ (next t tp tr ta (ts.trans us) rt t8 (ct.trans cu))
  rw [us];try frame_perm

end Reduce

end Harness.Sha2.FBatch32
