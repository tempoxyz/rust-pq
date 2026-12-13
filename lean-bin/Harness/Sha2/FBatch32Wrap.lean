import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32Spill
import Harness.Sha2.FBatch32Recycle
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16 Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem emptyLevel (s : State) (d : Info) (out : BitVec 64) (i z : Nat) :
    memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 32#64) 4 ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 48#64) 64 ∗
       ((s.sp + 112#64) ↦₆₄ rev64 d.tree) ∗
       memRegion (s.sp + 120#64) 40 ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 164#64) 4 ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 192#64) 64 ∗
       memRegion (s.sp + 256#64) 9216 ⊢ memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       memRegion (s.sp + 24#64) 9448 := by
  rw [memRegion_split' (b := (s.sp + 24#64)) (N := 9448) (n := 8) (k := 9440)
      (b' := (s.sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 9440) (n := 4) (k := 9436)
      (b' := (s.sp + 36#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 36#64)) (N := 9436) (n := 4) (k := 9432)
      (b' := (s.sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 40#64)) (N := 9432) (n := 8) (k := 9424)
      (b' := (s.sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 48#64)) (N := 9424) (n := 64) (k := 9360)
      (b' := (s.sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 112#64)) (N := 9360) (n := 8) (k := 9352)
      (b' := (s.sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 120#64)) (N := 9352) (n := 40) (k := 9312)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 160#64)) (N := 9312) (n := 4) (k := 9308)
      (b' := (s.sp + 164#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 164#64)) (N := 9308) (n := 4) (k := 9304)
      (b' := (s.sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 168#64)) (N := 9304) (n := 8) (k := 9296)
      (b' := (s.sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 176#64)) (N := 9296) (n := 8) (k := 9288)
      (b' := (s.sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 184#64)) (N := 9288) (n := 8) (k := 9280)
      (b' := (s.sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 192#64)) (N := 9280) (n := 64) (k := 9216)
      (b' := (s.sp + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 24#64) (rev64 d.tree >>> 56)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 36#64) (BitVec.ofNat 32 i)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 40#64) (BitVec.ofNat 64 z)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 112#64) (rev64 d.tree)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 160#64) (be32 d.kp)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 168#64) (BitVec.setWidth 64 (be32 d.kp >>> 16))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 176#64) (BitVec.setWidth 64 (be32 d.kp >>> 24))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 184#64) (0#64)) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem endLevel (s : State) (d : Info) (out : BitVec 64) (i z : Nat) :
    memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ prefixWord d) ∗
       memRegion (s.sp + 32#64) 4 ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 48#64) 4 ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.ofNat 32 (z+1)) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 64#64) ↦₆₄ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 72#64) ↦₆₄ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 80#64) ↦₆₄ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 88#64) ↦₆₄ (iv d).2.2.2.2.1) ∗
       ((s.sp + 96#64) ↦₆₄ (iv d).2.2.2.1) ∗
       ((s.sp + 104#64) ↦₆₄ (iv d).2.2.1) ∗
       ((s.sp + 112#64) ↦₆₄ (iv d).2.1) ∗
       ((s.sp + 120#64) ↦₆₄ (iv d).1) ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 16 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 168#64) 4 ∗
       memRegion (s.sp + 172#64) 4 ∗
       memRegion (s.sp + 176#64) 80 ∗
       memRegion (s.sp + 256#64) 9216 ⊢ memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       memRegion (s.sp + 24#64) 9448 := by
  rw [memRegion_split' (b := (s.sp + 24#64)) (N := 9448) (n := 8) (k := 9440)
      (b' := (s.sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 9440) (n := 4) (k := 9436)
      (b' := (s.sp + 36#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 36#64)) (N := 9436) (n := 4) (k := 9432)
      (b' := (s.sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 40#64)) (N := 9432) (n := 8) (k := 9424)
      (b' := (s.sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 48#64)) (N := 9424) (n := 4) (k := 9420)
      (b' := (s.sp + 52#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 52#64)) (N := 9420) (n := 4) (k := 9416)
      (b' := (s.sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 56#64)) (N := 9416) (n := 8) (k := 9408)
      (b' := (s.sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 64#64)) (N := 9408) (n := 8) (k := 9400)
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 72#64)) (N := 9400) (n := 8) (k := 9392)
      (b' := (s.sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 80#64)) (N := 9392) (n := 8) (k := 9384)
      (b' := (s.sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 88#64)) (N := 9384) (n := 8) (k := 9376)
      (b' := (s.sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 96#64)) (N := 9376) (n := 8) (k := 9368)
      (b' := (s.sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 104#64)) (N := 9368) (n := 8) (k := 9360)
      (b' := (s.sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 112#64)) (N := 9360) (n := 8) (k := 9352)
      (b' := (s.sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 120#64)) (N := 9352) (n := 8) (k := 9344)
      (b' := (s.sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 128#64)) (N := 9344) (n := 8) (k := 9336)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 136#64)) (N := 9336) (n := 16) (k := 9320)
      (b' := (s.sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 152#64)) (N := 9320) (n := 8) (k := 9312)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 160#64)) (N := 9312) (n := 8) (k := 9304)
      (b' := (s.sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 168#64)) (N := 9304) (n := 4) (k := 9300)
      (b' := (s.sp + 172#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 172#64)) (N := 9300) (n := 4) (k := 9296)
      (b' := (s.sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 176#64)) (N := 9296) (n := 80) (k := 9216)
      (b' := (s.sp + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 24#64) (prefixWord d)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 36#64) (BitVec.ofNat 32 i)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 40#64) (BitVec.ofNat 64 z)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 52#64) (BitVec.ofNat 32 (z+1))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 56#64) (firstWord d)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 64#64) ((iv d).2.2.2.2.2.2.2)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 72#64) ((iv d).2.2.2.2.2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 80#64) ((iv d).2.2.2.2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 88#64) ((iv d).2.2.2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 96#64) ((iv d).2.2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 104#64) ((iv d).2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 112#64) ((iv d).2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 120#64) ((iv d).1)) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem freeSlots (s : State) (d : Info) (out : BitVec 64) (i z : Nat) :
    memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ prefixWord d) ∗
       memRegion (s.sp + 32#64) 4 ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 48#64) 4 ∗
       ((s.sp + 52#64) ↦₃₂ 1#32) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 64#64) ↦₆₄ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 72#64) ↦₆₄ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 80#64) ↦₆₄ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 88#64) ↦₆₄ (iv d).2.2.2.2.1) ∗
       ((s.sp + 96#64) ↦₆₄ (iv d).2.2.2.1) ∗
       ((s.sp + 104#64) ↦₆₄ (iv d).2.2.1) ∗
       ((s.sp + 112#64) ↦₆₄ (iv d).2.1) ∗
       ((s.sp + 120#64) ↦₆₄ (iv d).1) ∗
       memRegion (s.sp + 128#64) 32 ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 164#64) 4 ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 192#64) 64 ⊢ memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ prefixWord d) ∗
       memRegion (s.sp + 32#64) 4 ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 48#64) 4 ∗
       ((s.sp + 52#64) ↦₃₂ 1#32) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 64#64) ↦₆₄ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 72#64) ↦₆₄ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 80#64) ↦₆₄ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 88#64) ↦₆₄ (iv d).2.2.2.2.1) ∗
       ((s.sp + 96#64) ↦₆₄ (iv d).2.2.2.1) ∗
       ((s.sp + 104#64) ↦₆₄ (iv d).2.2.1) ∗
       ((s.sp + 112#64) ↦₆₄ (iv d).2.1) ∗
       ((s.sp + 120#64) ↦₆₄ (iv d).1) ∗
       memRegion (s.sp + 128#64) 128 := by
  rw [memRegion_split' (b := (s.sp + 128#64)) (N := 128) (n := 32) (k := 96)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 160#64)) (N := 96) (n := 4) (k := 92)
      (b' := (s.sp + 164#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 164#64)) (N := 92) (n := 4) (k := 88)
      (b' := (s.sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 168#64)) (N := 88) (n := 8) (k := 80)
      (b' := (s.sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 176#64)) (N := 80) (n := 8) (k := 72)
      (b' := (s.sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 184#64)) (N := 72) (n := 8) (k := 64)
      (b' := (s.sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 160#64) (be32 d.kp)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 168#64) (BitVec.setWidth 64 (be32 d.kp >>> 16))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 176#64) (BitVec.setWidth 64 (be32 d.kp >>> 24))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 184#64) (0#64)) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem leafOnly (s : State) (d : Info) (out : BitVec 64) (i : Nat) :
    memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       memRegion (s.sp + 32#64) 4 ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 0) ∗
       memRegion (s.sp + 48#64) 64 ∗
       ((s.sp + 112#64) ↦₆₄ rev64 d.tree) ∗
       memRegion (s.sp + 120#64) 40 ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       memRegion (s.sp + 164#64) 4 ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 192#64) 64 ∗
       memRegion (s.sp + 256#64) 9216 ∗
       Tier s.sp d 0 (i*2^0) (2^0) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 13568#64) 1280 ⊢
    memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       memRegion (s.sp + 24#64) 9448 ∗
       Tier s.sp d 0 i 1 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 13568#64) 1280 := by
  refine Mgf.ent1 (F := (Tier s.sp d 0 i 1 ∗ d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 13568#64) 1280)) ?_ (emptyLevel s d out i 0) ?_
  · rw [Nat.pow_zero,Nat.mul_one];frame_perm
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem ready (s : State) (d : Info) (out : BitVec 64) (i z : Nat) :
    ((s.sp + 24#64) ↦₆₄ prefixWord d) ∗
       ((s.sp + 52#64) ↦₃₂ 1#32) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 64#64) ↦₆₄ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 72#64) ↦₆₄ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 80#64) ↦₆₄ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 88#64) ↦₆₄ (iv d).2.2.2.2.1) ∗
       ((s.sp + 96#64) ↦₆₄ (iv d).2.2.2.1) ∗
       ((s.sp + 104#64) ↦₆₄ (iv d).2.2.1) ∗
       ((s.sp + 112#64) ↦₆₄ (iv d).2.1) ∗
       ((s.sp + 120#64) ↦₆₄ (iv d).1) ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       (d.seed ↦ₛ enc64 (seedSt512 d.pk)) ∗ memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       memRegion (s.sp + 32#64) 4 ∗
       ((s.sp + 36#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       memRegion (s.sp + 48#64) 4 ∗
       memRegion (s.sp + 128#64) 32 ∗
       memRegion (s.sp + 164#64) 4 ∗
       memRegion (s.sp + 192#64) 64 ∗
       memRegion (s.sp + 256#64) 9216 ∗
       Tier s.sp d 0 (i*2^z) (2^z) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       memRegion (s.sp + 13568#64) 1280 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ⊢
    Level s.sp d i z 0 ∗
       Tier s.sp d 0 (i*2^(z-0)) (2^(z-0)) ∗
       memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       memRegion (s.sp + 32#64) 4 ∗
       memRegion (s.sp + 48#64) 4 ∗
       memRegion (s.sp + 136#64) 16 ∗
       memRegion (s.sp + 172#64) 4 ∗
       memRegion (s.sp + 256#64) 9216 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (d.seed ↦ₛ enc64 (seedSt512 d.pk)) := by
  refine Mgf.ent1 (F := (memRegion (s.sp + 256#64) 9216 ∗
       Tier s.sp d 0 (i*2^z) (2^z) ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       memRegion (s.sp + 13568#64) 1280 ∗
       (d.seed ↦ₛ enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K))) (by frame_perm) (freeSlots s d out i z) ?_
  rw [Level,Spilled,Nat.sub_zero,memRegion_split' (b := (s.sp + 13568#64)) (N := 1280) (n := 640) (k := 640)
      (b' := (s.sp + 14208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),memRegion_split' (b := (s.sp + 128#64)) (N := 128) (n := 8) (k := 120)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 136#64)) (N := 120) (n := 16) (k := 104)
      (b' := (s.sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 152#64)) (N := 104) (n := 8) (k := 96)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 160#64)) (N := 96) (n := 8) (k := 88)
      (b' := (s.sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 168#64)) (N := 88) (n := 4) (k := 84)
      (b' := (s.sp + 172#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 172#64)) (N := 84) (n := 4) (k := 80)
      (b' := (s.sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem closeLevel (s : State) (d : Info) (out : BitVec 64) (i z : Nat) :
    Level s.sp d i z z ∗
       Tier s.sp d z i 1 ∗
       memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       memRegion (s.sp + 32#64) 4 ∗
       memRegion (s.sp + 48#64) 4 ∗
       memRegion (s.sp + 136#64) 16 ∗
       memRegion (s.sp + 172#64) 4 ∗
       memRegion (s.sp + 256#64) 9216 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (d.seed ↦ₛ enc64 (seedSt512 d.pk)) ⊢
    memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       memRegion (s.sp + 24#64) 9448 ∗
       Tier s.sp d z i 1 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 13568#64) 1280 := by
  rw [Level,Spilled]
  refine Mgf.ent1 (F := (Tier s.sp d z i 1 ∗
       d.A ∗
       Tables ∗
       ((d.seed + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       (d.skp ↦ₛ d.sk) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (d.seed ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 13568#64) 1280)) ?_ (endLevel s d out i z) ?_
  · rw [memRegion_split' (b := (s.sp + 13568#64)) (N := 1280) (n := 640) (k := 640)
      (b' := (s.sp + 14208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
  exact Entails.of_eq (by frame_perm)

end Reduce

end Harness.Sha2.FBatch32
