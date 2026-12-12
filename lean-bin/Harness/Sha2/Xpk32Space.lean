import Harness.Sha2.Xpk32Init
import Harness.Sha2.Xpk32Reconstruct
import Harness.Perm
import Harness.Sha2.Xpk32Start
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

/-- Stack region after the WOTS+ result is materialized. -/
def Used (sp out seed sigp : BitVec 64) (len hp : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (leaf : List (BitVec 8))
    (dp : BitVec 64) (capF : Nat) : SepProp :=
  memRegion sp 16 ∗
  ((sp + 16#64) ↦₆₄ out) ∗
  ((sp + 24#64) ↦₆₄ seed) ∗
  memRegion (sp + 32#64) 72 ∗
  ((sp + 104#64) ↦₆₄ BitVec.ofNat 64 len) ∗
  ((sp + 112#64) ↦₆₄ sigp) ∗
  ((sp + 120#64) ↦₆₄ tree) ∗
  ((sp + 128#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
  memRegion (sp + 132#64) 4 ∗
  ((sp + 136#64) ↦₃₂ kp) ∗
  memRegion (sp + 140#64) 4 ∗
  ((sp + 144#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 8 16))) ∗
  ((sp + 152#64) ↦₆₄ 0#64) ∗
  ((sp + 160#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 16 16))) ∗
  ((sp + 168#64) ↦₆₄ 0#64) ∗
  ((sp + 176#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 24 16))) ∗
  ((sp + 184#64) ↦₆₄ 0#64) ∗
  ((sp + 192#64) ↦₆₄ (((be32 kp).extractLsb' 24 16) ++ ((be32 kp).extractLsb' 16 16) ++ ((be32 kp).extractLsb' 8 16) ++ ((be32 kp).extractLsb' 0 16))) ∗
  ((sp + 200#64) ↦₆₄ 0#64) ∗
  ((sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
  ((sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
  ((sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
  ((sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
  ((sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
  ((sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
  ((sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
  ((sp + 264#64) ↦₆₄ rev64 tree) ∗
  memRegion (sp + 272#64) 4 ∗
  ((sp + 276#64) ↦₃₂ layer) ∗
  ((sp + 280#64) ↦ₛ leaf) ∗
  ((sp + 312#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
  ((sp + 320#64) ↦₆₄ dp) ∗
  ((sp + 328#64) ↦₆₄ 67#64) ∗
  memRegion (sp + 336#64) 4288 ∗
  memRegion (sp + 4624#64) 28 ∗
  memRegion (sp + 4652#64) 36

/-- Only these words remain live at the entry to the authentication path. -/
def Live (sp out seed sigp : BitVec 64) (len hp : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (leaf : List (BitVec 8)) : SepProp :=
  memRegion sp 16 ∗
  ((sp + 16#64) ↦₆₄ out) ∗
  ((sp + 24#64) ↦₆₄ seed) ∗
  memRegion (sp + 32#64) 72 ∗
  ((sp + 104#64) ↦₆₄ BitVec.ofNat 64 len) ∗
  ((sp + 112#64) ↦₆₄ sigp) ∗
  memRegion (sp + 120#64) 8 ∗
  ((sp + 128#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
  memRegion (sp + 132#64) 4 ∗
  ((sp + 136#64) ↦₃₂ kp) ∗
  memRegion (sp + 140#64) 68 ∗
  ((sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
  ((sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
  ((sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
  ((sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
  ((sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
  ((sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
  ((sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
  ((sp + 264#64) ↦₆₄ rev64 tree) ∗
  memRegion (sp + 272#64) 4 ∗
  ((sp + 276#64) ↦₃₂ layer) ∗
  ((sp + 280#64) ↦ₛ leaf) ∗
  memRegion (sp + 312#64) 4376

theorem shrink (sp out seed sigp : BitVec 64) (len hp : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (leaf : List (BitVec 8))
    (dp : BitVec 64) (capF : Nat) :
    Used sp out seed sigp len hp layer tree kp leaf dp capF ⊢
    Live sp out seed sigp len hp layer tree kp leaf := by
  rw [Used,Live,
    memRegion_split' (b := (sp + 140#64)) (N := 68) (n := 4) (k := 64)
      (b' := (sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 144#64)) (N := 64) (n := 8) (k := 56)
      (b' := (sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 152#64)) (N := 56) (n := 8) (k := 48)
      (b' := (sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 160#64)) (N := 48) (n := 8) (k := 40)
      (b' := (sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 168#64)) (N := 40) (n := 8) (k := 32)
      (b' := (sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 176#64)) (N := 32) (n := 8) (k := 24)
      (b' := (sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 184#64)) (N := 24) (n := 8) (k := 16)
      (b' := (sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 192#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 312#64)) (N := 4376) (n := 8) (k := 4368)
      (b' := (sp + 320#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 320#64)) (N := 4368) (n := 8) (k := 4360)
      (b' := (sp + 328#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 328#64)) (N := 4360) (n := 8) (k := 4352)
      (b' := (sp + 336#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 336#64)) (N := 4352) (n := 4288) (k := 64)
      (b' := (sp + 4624#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 4624#64)) (N := 64) (n := 28) (k := 36)
      (b' := (sp + 4652#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  try simp only [sepConj_assoc]
  repeat' first | apply sepConj_mono | exact Entails.refl _ | apply pointsTo64_entails_memRegion


theorem release (sp out seed sigp : BitVec 64) (len hp : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (leaf : List (BitVec 8)) (h : leaf.length = 32) :
    Live sp out seed sigp len hp layer tree kp leaf ⊢ memRegion sp 4688 := by
  rw [Live,
    memRegion_split' (b := sp) (N := 4688) (n := 16) (k := 4672)
      (b' := (sp + 16#64)) rfl rfl (by decide),
    memRegion_split' (b := (sp + 16#64)) (N := 4672) (n := 8) (k := 4664)
      (b' := (sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 24#64)) (N := 4664) (n := 8) (k := 4656)
      (b' := (sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 32#64)) (N := 4656) (n := 72) (k := 4584)
      (b' := (sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 104#64)) (N := 4584) (n := 8) (k := 4576)
      (b' := (sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 112#64)) (N := 4576) (n := 8) (k := 4568)
      (b' := (sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 120#64)) (N := 4568) (n := 8) (k := 4560)
      (b' := (sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 128#64)) (N := 4560) (n := 4) (k := 4556)
      (b' := (sp + 132#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 132#64)) (N := 4556) (n := 4) (k := 4552)
      (b' := (sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 136#64)) (N := 4552) (n := 4) (k := 4548)
      (b' := (sp + 140#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 140#64)) (N := 4548) (n := 68) (k := 4480)
      (b' := (sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 208#64)) (N := 4480) (n := 8) (k := 4472)
      (b' := (sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 216#64)) (N := 4472) (n := 8) (k := 4464)
      (b' := (sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 224#64)) (N := 4464) (n := 8) (k := 4456)
      (b' := (sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 232#64)) (N := 4456) (n := 8) (k := 4448)
      (b' := (sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 240#64)) (N := 4448) (n := 8) (k := 4440)
      (b' := (sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 248#64)) (N := 4440) (n := 8) (k := 4432)
      (b' := (sp + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 256#64)) (N := 4432) (n := 8) (k := 4424)
      (b' := (sp + 264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 264#64)) (N := 4424) (n := 8) (k := 4416)
      (b' := (sp + 272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 272#64)) (N := 4416) (n := 4) (k := 4412)
      (b' := (sp + 276#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 276#64)) (N := 4412) (n := 4) (k := 4408)
      (b' := (sp + 280#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 280#64)) (N := 4408) (n := 32) (k := 4376)
      (b' := (sp + 312#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  try simp only [sepConj_assoc]
  repeat' first | apply sepConj_mono | exact Entails.refl _ | apply pointsTo64_entails_memRegion | apply pointsTo32_entails_memRegion | exact pointsToBytes_entails_memRegion_of_length h


theorem local_frame (sp : BitVec 64) :
    memRegion sp 4688 =
    (memRegion sp 16 ∗
       memRegion (sp + 16#64) 8 ∗
       memRegion (sp + 24#64) 8 ∗
       memRegion (sp + 32#64) 72 ∗
       memRegion (sp + 104#64) 8 ∗
       memRegion (sp + 112#64) 8 ∗
       memRegion (sp + 120#64) 8 ∗
       memRegion (sp + 128#64) 4 ∗
       memRegion (sp + 132#64) 4 ∗
       memRegion (sp + 136#64) 4 ∗
       memRegion (sp + 140#64) 4 ∗
       memRegion (sp + 144#64) 8 ∗
       memRegion (sp + 152#64) 8 ∗
       memRegion (sp + 160#64) 8 ∗
       memRegion (sp + 168#64) 8 ∗
       memRegion (sp + 176#64) 8 ∗
       memRegion (sp + 184#64) 8 ∗
       memRegion (sp + 192#64) 8 ∗
       memRegion (sp + 200#64) 8 ∗
       memRegion (sp + 208#64) 8 ∗
       memRegion (sp + 216#64) 8 ∗
       memRegion (sp + 224#64) 8 ∗
       memRegion (sp + 232#64) 8 ∗
       memRegion (sp + 240#64) 8 ∗
       memRegion (sp + 248#64) 8 ∗
       memRegion (sp + 256#64) 8 ∗
       memRegion (sp + 264#64) 8 ∗
       memRegion (sp + 272#64) 4 ∗
       memRegion (sp + 276#64) 4 ∗
       memRegion (sp + 280#64) 32 ∗
       memRegion (sp + 312#64) 24 ∗
       memRegion (sp + 336#64) 4288 ∗
       memRegion (sp + 4624#64) 28 ∗
       memRegion (sp + 4652#64) 36) := by
  rw [memRegion_split' (b := sp) (N := 4688) (n := 16) (k := 4672)
      (b' := (sp + 16#64)) rfl rfl (by decide),
    memRegion_split' (b := (sp + 16#64)) (N := 4672) (n := 8) (k := 4664)
      (b' := (sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 24#64)) (N := 4664) (n := 8) (k := 4656)
      (b' := (sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 32#64)) (N := 4656) (n := 72) (k := 4584)
      (b' := (sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 104#64)) (N := 4584) (n := 8) (k := 4576)
      (b' := (sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 112#64)) (N := 4576) (n := 8) (k := 4568)
      (b' := (sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 120#64)) (N := 4568) (n := 8) (k := 4560)
      (b' := (sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 128#64)) (N := 4560) (n := 4) (k := 4556)
      (b' := (sp + 132#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 132#64)) (N := 4556) (n := 4) (k := 4552)
      (b' := (sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 136#64)) (N := 4552) (n := 4) (k := 4548)
      (b' := (sp + 140#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 140#64)) (N := 4548) (n := 4) (k := 4544)
      (b' := (sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 144#64)) (N := 4544) (n := 8) (k := 4536)
      (b' := (sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 152#64)) (N := 4536) (n := 8) (k := 4528)
      (b' := (sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 160#64)) (N := 4528) (n := 8) (k := 4520)
      (b' := (sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 168#64)) (N := 4520) (n := 8) (k := 4512)
      (b' := (sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 176#64)) (N := 4512) (n := 8) (k := 4504)
      (b' := (sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 184#64)) (N := 4504) (n := 8) (k := 4496)
      (b' := (sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 192#64)) (N := 4496) (n := 8) (k := 4488)
      (b' := (sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 200#64)) (N := 4488) (n := 8) (k := 4480)
      (b' := (sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 208#64)) (N := 4480) (n := 8) (k := 4472)
      (b' := (sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 216#64)) (N := 4472) (n := 8) (k := 4464)
      (b' := (sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 224#64)) (N := 4464) (n := 8) (k := 4456)
      (b' := (sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 232#64)) (N := 4456) (n := 8) (k := 4448)
      (b' := (sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 240#64)) (N := 4448) (n := 8) (k := 4440)
      (b' := (sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 248#64)) (N := 4440) (n := 8) (k := 4432)
      (b' := (sp + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 256#64)) (N := 4432) (n := 8) (k := 4424)
      (b' := (sp + 264#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 264#64)) (N := 4424) (n := 8) (k := 4416)
      (b' := (sp + 272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 272#64)) (N := 4416) (n := 4) (k := 4412)
      (b' := (sp + 276#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 276#64)) (N := 4412) (n := 4) (k := 4408)
      (b' := (sp + 280#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 280#64)) (N := 4408) (n := 32) (k := 4376)
      (b' := (sp + 312#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 312#64)) (N := 4376) (n := 24) (k := 4352)
      (b' := (sp + 336#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 336#64)) (N := 4352) (n := 4288) (k := 64)
      (b' := (sp + 4624#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 4624#64)) (N := 64) (n := 28) (k := 36)
      (b' := (sp + 4652#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]

theorem stack_layout (sp : BitVec 64) :
    stackFrameAt sp 10096 =
      (stackFrameAt sp 96 ∗ memRegion (sp - 4784#64) 4688 ∗ stackFrameAt (sp - 4784#64) skbFrame) := by
  rw [show 10096 = 96 + (4688 + 5312) from rfl,
      stackFrameAt_split sp 96 (4688 + 5312),stackFrameAt_split _ 4688 5312,
      stackFrameAt_eq_memRegion _ 4688]
  rw [show sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 4688 = sp - 4784#64 from by bv_omega]
  <;> try rfl

end Harness.Sha2.Xpk32
