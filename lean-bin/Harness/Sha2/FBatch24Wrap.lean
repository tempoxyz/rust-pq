import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch24Spill
import Harness.Sha2.FBatch24Recycle
import Harness.Sha2.Fpk24View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg24 Harness.Sha2.ThashVals16 Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk24 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem emptyLevel (s : State) (d : Info) (out : BitVec 64) (i z : Nat) :
    memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       ((s.sp + 16#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 24#64) 4 ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 40#64) 40 ∗
       ((s.sp + 80#64) ↦₆₄ rev64 d.tree) ∗
       memRegion (s.sp + 88#64) 40 ∗
       ((s.sp + 128#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 132#64) 4 ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 152#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 160#64) 64 ∗
       memRegion (s.sp + 224#64) 9216 ⊢ memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 16#64) 9424 := by
  rw [memRegion_split' (b := (s.sp + 16#64)) (N := 9424) (n := 8) (k := 9416)
      (b' := (s.sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 24#64)) (N := 9416) (n := 4) (k := 9412)
      (b' := (s.sp + 28#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 28#64)) (N := 9412) (n := 4) (k := 9408)
      (b' := (s.sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 9408) (n := 8) (k := 9400)
      (b' := (s.sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 40#64)) (N := 9400) (n := 40) (k := 9360)
      (b' := (s.sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 80#64)) (N := 9360) (n := 8) (k := 9352)
      (b' := (s.sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 88#64)) (N := 9352) (n := 40) (k := 9312)
      (b' := (s.sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 128#64)) (N := 9312) (n := 4) (k := 9308)
      (b' := (s.sp + 132#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 132#64)) (N := 9308) (n := 4) (k := 9304)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 136#64)) (N := 9304) (n := 8) (k := 9296)
      (b' := (s.sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 144#64)) (N := 9296) (n := 8) (k := 9288)
      (b' := (s.sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 152#64)) (N := 9288) (n := 8) (k := 9280)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 160#64)) (N := 9280) (n := 64) (k := 9216)
      (b' := (s.sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 16#64) (rev64 d.tree >>> 56)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 28#64) (BitVec.ofNat 32 i)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 32#64) (BitVec.ofNat 64 z)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 80#64) (rev64 d.tree)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 128#64) (be32 d.kp)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 136#64) (BitVec.setWidth 64 (be32 d.kp >>> 16))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 144#64) (BitVec.setWidth 64 (be32 d.kp >>> 24))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 152#64) (0#64)) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem endLevel (s : State) (d : Info) (out : BitVec 64) (i z : Nat) :
    memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       ((s.sp + 16#64) ↦₆₄ prefixWord d) ∗
       memRegion (s.sp + 24#64) 4 ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 40#64) 4 ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (z+1)) ∗
       ((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 56#64) ↦₆₄ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 64#64) ↦₆₄ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 72#64) ↦₆₄ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 80#64) ↦₆₄ (iv d).2.2.2.2.1) ∗
       ((s.sp + 88#64) ↦₆₄ (iv d).2.2.2.1) ∗
       ((s.sp + 96#64) ↦₆₄ (iv d).2.2.1) ∗
       memRegion (s.sp + 104#64) 16 ∗
       ((s.sp + 120#64) ↦₆₄ (iv d).2.1) ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 4 ∗
       memRegion (s.sp + 156#64) 4 ∗
       memRegion (s.sp + 160#64) 64 ∗
       memRegion (s.sp + 224#64) 9216 ⊢ memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 16#64) 9424 := by
  rw [memRegion_split' (b := (s.sp + 16#64)) (N := 9424) (n := 8) (k := 9416)
      (b' := (s.sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 24#64)) (N := 9416) (n := 4) (k := 9412)
      (b' := (s.sp + 28#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 28#64)) (N := 9412) (n := 4) (k := 9408)
      (b' := (s.sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 9408) (n := 8) (k := 9400)
      (b' := (s.sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 40#64)) (N := 9400) (n := 4) (k := 9396)
      (b' := (s.sp + 44#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 44#64)) (N := 9396) (n := 4) (k := 9392)
      (b' := (s.sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 48#64)) (N := 9392) (n := 8) (k := 9384)
      (b' := (s.sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 56#64)) (N := 9384) (n := 8) (k := 9376)
      (b' := (s.sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 64#64)) (N := 9376) (n := 8) (k := 9368)
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 72#64)) (N := 9368) (n := 8) (k := 9360)
      (b' := (s.sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 80#64)) (N := 9360) (n := 8) (k := 9352)
      (b' := (s.sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 88#64)) (N := 9352) (n := 8) (k := 9344)
      (b' := (s.sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 96#64)) (N := 9344) (n := 8) (k := 9336)
      (b' := (s.sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 104#64)) (N := 9336) (n := 16) (k := 9320)
      (b' := (s.sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 120#64)) (N := 9320) (n := 8) (k := 9312)
      (b' := (s.sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 128#64)) (N := 9312) (n := 8) (k := 9304)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 136#64)) (N := 9304) (n := 8) (k := 9296)
      (b' := (s.sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 144#64)) (N := 9296) (n := 8) (k := 9288)
      (b' := (s.sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 152#64)) (N := 9288) (n := 4) (k := 9284)
      (b' := (s.sp + 156#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 156#64)) (N := 9284) (n := 4) (k := 9280)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 160#64)) (N := 9280) (n := 64) (k := 9216)
      (b' := (s.sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 16#64) (prefixWord d)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 28#64) (BitVec.ofNat 32 i)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 32#64) (BitVec.ofNat 64 z)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 44#64) (BitVec.ofNat 32 (z+1))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 48#64) (firstWord d)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 56#64) ((iv d).2.2.2.2.2.2.2)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 64#64) ((iv d).2.2.2.2.2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 72#64) ((iv d).2.2.2.2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 80#64) ((iv d).2.2.2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 88#64) ((iv d).2.2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 96#64) ((iv d).2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 120#64) ((iv d).2.1)) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem freeSlots (s : State) (d : Info) (out : BitVec 64) (i z : Nat) :
    memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       ((s.sp + 16#64) ↦₆₄ prefixWord d) ∗
       memRegion (s.sp + 24#64) 4 ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 40#64) 4 ∗
       ((s.sp + 44#64) ↦₃₂ 1#32) ∗
       ((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 56#64) ↦₆₄ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 64#64) ↦₆₄ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 72#64) ↦₆₄ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 80#64) ↦₆₄ (iv d).2.2.2.2.1) ∗
       ((s.sp + 88#64) ↦₆₄ (iv d).2.2.2.1) ∗
       ((s.sp + 96#64) ↦₆₄ (iv d).2.2.1) ∗
       memRegion (s.sp + 104#64) 16 ∗
       ((s.sp + 120#64) ↦₆₄ (iv d).2.1) ∗
       ((s.sp + 128#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 132#64) 4 ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 152#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 160#64) 64 ⊢ memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       ((s.sp + 16#64) ↦₆₄ prefixWord d) ∗
       memRegion (s.sp + 24#64) 4 ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 40#64) 4 ∗
       ((s.sp + 44#64) ↦₃₂ 1#32) ∗
       ((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 56#64) ↦₆₄ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 64#64) ↦₆₄ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 72#64) ↦₆₄ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 80#64) ↦₆₄ (iv d).2.2.2.2.1) ∗
       ((s.sp + 88#64) ↦₆₄ (iv d).2.2.2.1) ∗
       ((s.sp + 96#64) ↦₆₄ (iv d).2.2.1) ∗
       memRegion (s.sp + 104#64) 16 ∗
       ((s.sp + 120#64) ↦₆₄ (iv d).2.1) ∗
       memRegion (s.sp + 128#64) 96 := by
  rw [memRegion_split' (b := (s.sp + 128#64)) (N := 96) (n := 4) (k := 92)
      (b' := (s.sp + 132#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 132#64)) (N := 92) (n := 4) (k := 88)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 136#64)) (N := 88) (n := 8) (k := 80)
      (b' := (s.sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 144#64)) (N := 80) (n := 8) (k := 72)
      (b' := (s.sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 152#64)) (N := 72) (n := 8) (k := 64)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 128#64) (be32 d.kp)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 136#64) (BitVec.setWidth 64 (be32 d.kp >>> 16))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 144#64) (BitVec.setWidth 64 (be32 d.kp >>> 24))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 152#64) (0#64)) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem leafOnly (s : State) (d : Info) (out : BitVec 64) (i : Nat) :
    memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       ((s.sp + 16#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 24#64) 4 ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 0) ∗
       memRegion (s.sp + 40#64) 40 ∗
       ((s.sp + 80#64) ↦₆₄ rev64 d.tree) ∗
       memRegion (s.sp + 88#64) 40 ∗
       ((s.sp + 128#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 132#64) 4 ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 152#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 160#64) 64 ∗
       memRegion (s.sp + 224#64) 9216 ∗
       Tier s.sp d 0 (i*2^0) (2^0) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 12512#64) 1280 ⊢
    memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 16#64) 9424 ∗
       Tier s.sp d 0 i 1 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 12512#64) 1280 := by
  refine Mgf.ent1 (F := (Tier s.sp d 0 i 1 ∗ d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 12512#64) 1280)) ?_ (emptyLevel s d out i 0) ?_
  · rw [Nat.pow_zero,Nat.mul_one];frame_perm
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem ready (s : State) (d : Info) (out : BitVec 64) (i z : Nat) :
    ((s.sp + 16#64) ↦₆₄ prefixWord d) ∗
       ((s.sp + 44#64) ↦₃₂ 1#32) ∗
       ((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 56#64) ↦₆₄ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 64#64) ↦₆₄ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 72#64) ↦₆₄ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 80#64) ↦₆₄ (iv d).2.2.2.2.1) ∗
       ((s.sp + 88#64) ↦₆₄ (iv d).2.2.2.1) ∗
       ((s.sp + 96#64) ↦₆₄ (iv d).2.2.1) ∗
       ((s.sp + 120#64) ↦₆₄ (iv d).2.1) ∗
       ((s.sp + 128#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 152#64) ↦₆₄ 0#64) ∗
       (d.seed ↦ₛ enc64 (seedSt512 d.pk)) ∗ memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 24#64) 4 ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 40#64) 4 ∗
       memRegion (s.sp + 104#64) 16 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 160#64) 64 ∗
       memRegion (s.sp + 224#64) 9216 ∗
       Tier s.sp d 0 (i*2^z) (2^z) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       memRegion (s.sp + 12512#64) 1280 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ⊢
    Level s.sp d i z 0 ∗
       Tier s.sp d 0 (i*2^(z-0)) (2^(z-0)) ∗
       memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 24#64) 4 ∗
       memRegion (s.sp + 40#64) 4 ∗
       memRegion (s.sp + 104#64) 16 ∗
       memRegion (s.sp + 156#64) 4 ∗
       memRegion (s.sp + 224#64) 9216 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (d.seed ↦ₛ enc64 (seedSt512 d.pk)) := by
  refine Mgf.ent1 (F := (memRegion (s.sp + 224#64) 9216 ∗
       Tier s.sp d 0 (i*2^z) (2^z) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       memRegion (s.sp + 12512#64) 1280 ∗
       (d.seed ↦ₛ enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K))) (by frame_perm) (freeSlots s d out i z) ?_
  rw [Level,Spilled,Nat.sub_zero,memRegion_split' (b := (s.sp + 12512#64)) (N := 1280) (n := 640) (k := 640)
      (b' := (s.sp + 13152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),memRegion_split' (b := (s.sp + 128#64)) (N := 96) (n := 8) (k := 88)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 136#64)) (N := 88) (n := 8) (k := 80)
      (b' := (s.sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 144#64)) (N := 80) (n := 8) (k := 72)
      (b' := (s.sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 152#64)) (N := 72) (n := 4) (k := 68)
      (b' := (s.sp + 156#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 156#64)) (N := 68) (n := 4) (k := 64)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem closeLevel (s : State) (d : Info) (out : BitVec 64) (i z : Nat) :
    Level s.sp d i z z ∗
       Tier s.sp d z i 1 ∗
       memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 24#64) 4 ∗
       memRegion (s.sp + 40#64) 4 ∗
       memRegion (s.sp + 104#64) 16 ∗
       memRegion (s.sp + 156#64) 4 ∗
       memRegion (s.sp + 224#64) 9216 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (d.seed ↦ₛ enc64 (seedSt512 d.pk)) ⊢
    memRegion s.sp 8 ∗
       ((s.sp + 8#64) ↦₆₄ out) ∗
       memRegion (s.sp + 16#64) 9424 ∗
       Tier s.sp d z i 1 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 12512#64) 1280 := by
  rw [Level,Spilled]
  refine Mgf.ent1 (F := (Tier s.sp d z i 1 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 12512#64) 1280)) ?_ (endLevel s d out i z) ?_
  · rw [memRegion_split' (b := (s.sp + 12512#64)) (N := 1280) (n := 640) (k := 640)
      (b' := (s.sp + 13152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
  exact Entails.of_eq (by frame_perm)

end Reduce

end Harness.Sha2.FBatch24
