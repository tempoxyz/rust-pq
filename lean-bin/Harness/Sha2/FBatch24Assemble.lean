import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch24WordA
import Harness.Sha2.FBatch24WordB
import Harness.Sha2.FBatch24WordC
import Harness.Sha2.FBatch24WordD
import Harness.Sha2.FBatch24WordE
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Fpk24View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg24 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk24 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 42000000 in
theorem assemble (s : State) (d : Info) (p : BitVec 64) (j h ti : Nat) (l r : Parts)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222b0c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (rk : Duo s d p j ti l r)
    (next : ∀ t : State, t.pc = 0x222ce4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Work t d j → t.readReg64 (.gpr 8#5) = 0#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗
       ((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 136#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 160#64) 64 ∗
       ((s.sp + 13152#64) ↦ₛ enc64 (Spec.SHA512.blockWords (payloadBlock d h ti l r))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗
       ((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 136#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 160#64) 64 ∗
       memRegion (s.sp + 13152#64) 128 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 160#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 168#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 176#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 184#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 192#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 200#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 208#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 13152#64)) (N := 128) (n := 8) (k := 120)
      (b' := (s.sp + 13160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 13160#64)) (N := 120) (n := 8) (k := 112)
      (b' := (s.sp + 13168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 13168#64)) (N := 112) (n := 8) (k := 104)
      (b' := (s.sp + 13176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 13176#64)) (N := 104) (n := 8) (k := 96)
      (b' := (s.sp + 13184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 13184#64)) (N := 96) (n := 8) (k := 88)
      (b' := (s.sp + 13192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 13192#64)) (N := 88) (n := 8) (k := 80)
      (b' := (s.sp + 13200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 13200#64)) (N := 80) (n := 8) (k := 72)
      (b' := (s.sp + 13208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 13208#64)) (N := 72) (n := 8) (k := 64)
      (b' := (s.sp + 13216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 13216#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 13224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 13224#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 13232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 13232#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 13240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 13240#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 13248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 13248#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 13256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 13256#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 13264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 13264#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 13272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine C512.pre_eq ?_ (step0 s d p j h ti l r
    (memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 192#64) 8 ∗
       memRegion (s.sp + 200#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 13160#64) 8 ∗
       memRegion (s.sp + 13176#64) 8 ∗
       memRegion (s.sp + 13184#64) 8 ∗
       memRegion (s.sp + 13192#64) 8 ∗
       memRegion (s.sp + 13200#64) 8 ∗
       memRegion (s.sp + 13208#64) 8 ∗
       memRegion (s.sp + 13216#64) 8 ∗
       memRegion (s.sp + 13224#64) 8 ∗
       memRegion (s.sp + 13232#64) 8 ∗
       memRegion (s.sp + 13240#64) 8 ∗
       memRegion (s.sp + 13248#64) 8 ∗
       memRegion (s.sp + 13256#64) 8 ∗
       memRegion (s.sp + 13264#64) 8 ∗
       memRegion (s.sp + 13272#64) 8 ∗ F) target post hpc hrun hal rk ?_)
  · frame_perm
  intro t0 v160 v13152 v13168 pc0 run0 al0 sp0 r0 c0 e160 e13152 e13168
  subst v160 v13152 v13168
  refine C512.pre_eq ?_ (step1 t0 d p j h ti l r
    (((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 136#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 13152#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 13168#64) ↦₆₄ thirdWord (BitVec.ofNat 32 (h+1)) (BitVec.ofNat 32 ti) l) ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 13176#64) 8 ∗
       memRegion (s.sp + 13184#64) 8 ∗
       memRegion (s.sp + 13192#64) 8 ∗
       memRegion (s.sp + 13200#64) 8 ∗
       memRegion (s.sp + 13208#64) 8 ∗
       memRegion (s.sp + 13216#64) 8 ∗
       memRegion (s.sp + 13224#64) 8 ∗
       memRegion (s.sp + 13232#64) 8 ∗
       memRegion (s.sp + 13240#64) 8 ∗
       memRegion (s.sp + 13248#64) 8 ∗
       memRegion (s.sp + 13256#64) 8 ∗
       memRegion (s.sp + 13264#64) 8 ∗
       memRegion (s.sp + 13272#64) 8 ∗ F) target post pc0 run0 al0 r0 ?_)
  · rw [sp0];frame_perm
  intro t1 v168 v192 v200 v13160 pc1 run1 al1 sp1 r1 c1 e168 e192 e200 e13160
  subst v168 v192 v200 v13160
  rw [sp0] at sp1 ⊢
  refine C512.pre_eq ?_ (step2 t1 d p j h ti l r
    (((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 136#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 160#64) ↦₆₄ l.m0) ∗
       ((s.sp + 168#64) ↦₆₄ l.m1) ∗
       ((s.sp + 13152#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 13160#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 13168#64) ↦₆₄ thirdWord (BitVec.ofNat 32 (h+1)) (BitVec.ofNat 32 ti) l) ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 13200#64) 8 ∗
       memRegion (s.sp + 13208#64) 8 ∗
       memRegion (s.sp + 13216#64) 8 ∗
       memRegion (s.sp + 13224#64) 8 ∗
       memRegion (s.sp + 13232#64) 8 ∗
       memRegion (s.sp + 13240#64) 8 ∗
       memRegion (s.sp + 13248#64) 8 ∗
       memRegion (s.sp + 13256#64) 8 ∗
       memRegion (s.sp + 13264#64) 8 ∗
       memRegion (s.sp + 13272#64) 8 ∗ F) target post pc1 run1 al1 r1 ?_)
  · rw [sp1];frame_perm
  intro t2 v176 v13176 v13184 v13192 pc2 run2 al2 sp2 r2 c2 e176 e13176 e13184 e13192
  subst v176 v13176 v13184 v13192
  rw [sp1] at sp2 ⊢
  refine C512.pre_eq ?_ (step3 t2 d p j h ti l r
    (((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 136#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 160#64) ↦₆₄ l.m0) ∗
       ((s.sp + 168#64) ↦₆₄ l.m1) ∗
       ((s.sp + 192#64) ↦₆₄ rev64 l.m0) ∗
       ((s.sp + 200#64) ↦₆₄ rev64 l.m1) ∗
       ((s.sp + 13152#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 13160#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 13168#64) ↦₆₄ thirdWord (BitVec.ofNat 32 (h+1)) (BitVec.ofNat 32 ti) l) ∗
       ((s.sp + 13176#64) ↦₆₄ rev64 l.m0) ∗
       ((s.sp + 13184#64) ↦₆₄ rev64 l.m1) ∗
       ((s.sp + 13192#64) ↦₆₄ rev64 (middleWord l r)) ∗
       memRegion (s.sp + 13200#64) 8 ∗
       memRegion (s.sp + 13208#64) 8 ∗
       memRegion (s.sp + 13216#64) 8 ∗
       memRegion (s.sp + 13224#64) 8 ∗
       memRegion (s.sp + 13232#64) 8 ∗
       memRegion (s.sp + 13240#64) 8 ∗
       memRegion (s.sp + 13248#64) 8 ∗
       memRegion (s.sp + 13256#64) 8 ∗
       memRegion (s.sp + 13264#64) 8 ∗
       memRegion (s.sp + 13272#64) 8 ∗ F) target post pc2 run2 al2 r2 ?_)
  · rw [sp2];frame_perm
  intro t3 v184 v208 v216 pc3 run3 al3 sp3 r3 c3 e184 e208 e216
  subst v184 v208 v216
  rw [sp2] at sp3 ⊢
  refine C512.pre_eq ?_ (step4 t3 d p j h ti l r
    (((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 136#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 160#64) ↦₆₄ l.m0) ∗
       ((s.sp + 168#64) ↦₆₄ l.m1) ∗
       ((s.sp + 176#64) ↦₆₄ r.m0) ∗
       ((s.sp + 184#64) ↦₆₄ r.m1) ∗
       ((s.sp + 192#64) ↦₆₄ rev64 l.m0) ∗
       ((s.sp + 200#64) ↦₆₄ rev64 l.m1) ∗
       ((s.sp + 13152#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 13160#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 13168#64) ↦₆₄ thirdWord (BitVec.ofNat 32 (h+1)) (BitVec.ofNat 32 ti) l) ∗
       ((s.sp + 13176#64) ↦₆₄ rev64 l.m0) ∗
       ((s.sp + 13184#64) ↦₆₄ rev64 l.m1) ∗
       ((s.sp + 13192#64) ↦₆₄ rev64 (middleWord l r)) ∗ F) target post pc3 run3 al3 r3 ?_)
  · rw [sp3];frame_perm
  intro t4 v13200 v13208 v13216 v13224 v13232 v13240 v13248 v13256 v13264 v13272 pc4 run4 al4 sp4 r4 zero c4 e13200 e13208 e13216 e13224 e13232 e13240 e13248 e13256 e13264 e13272
  subst v13200 v13208 v13216 v13224 v13232 v13240 v13248 v13256 v13264 v13272
  rw [sp3] at sp4 ⊢
  refine SepWP.weaken_pre ?_ (next t4 pc4 run4 al4 sp4 r4 zero (c4.trans (c3.trans (c2.trans (c1.trans c0)))))
  rw [encoded,memRegion_split' (b := (s.sp + 160#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 168#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 176#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 184#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 192#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 200#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 208#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 160#64) (l.m0)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 168#64) (l.m1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 176#64) (r.m0)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 184#64) (r.m1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 192#64) (rev64 l.m0)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 200#64) (rev64 l.m1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 208#64) (rev64 r.m0)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 216#64) (rev64 r.m1)) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem construct (s : State) (d : Info) (p : BitVec 64) (j h ti : Nat) (l r : Parts) (hms : MemsetOk)
    (hOut : (s.sp + 9440#64) + (BitVec.ofNat 64 j * 48#64) = p)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222a70#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 ti) (hmem : s.readReg64 (.gpr 15#5) = (s.sp + 9440#64))
    (wk : Work s d j)
    (next : ∀ t : State, t.pc = 0x222ce4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Work t d j → t.readReg64 (.gpr 8#5) = 0#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗
       ((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 136#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 160#64) 64 ∗
       ((s.sp + 13152#64) ↦ₛ enc64 (Spec.SHA512.blockWords (payloadBlock d h ti l r))) ∗
       ((s.sp + 13280#64) ↦ₛ List.replicate 512 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((p ↦ₛ l.bytes) ∗
       ((p + 24#64) ↦ₛ r.bytes) ∗
       ((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 136#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 160#64) 64 ∗
       memRegion (s.sp + 13152#64) 640 ∗ F) post := by
  refine C512.pre_eq ?_ (prepare s d p j ti l r hms hOut
    (((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 136#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗ memRegion (s.sp + 160#64) 64 ∗ memRegion (s.sp + 13152#64) 128 ∗ F)
    target post hpc hrun hal x8 hmem wk ?_)
  · rw [memRegion_split' (b := (s.sp + 13152#64)) (N := 640) (n := 128) (k := 512)
      (b' := (s.sp + 13280#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro u up ur ua us ru cu
  refine C512.pre_eq ?_ (assemble u d p j h ti l r
    (((s.sp + 13280#64) ↦ₛ List.replicate 512 0#8) ∗ F) target post up ur ua ru ?_)
  · rw [us];try frame_perm
  intro t tp tr ta ts rt t8 ct
  refine C512.pre_eq ?_ (next t tp tr ta (ts.trans us) rt t8 (ct.trans cu))
  rw [us];try frame_perm

end Reduce

end Harness.Sha2.FBatch24
