import Harness.Sha2.Xpk16Init
import Harness.Sha2.Xpk16Reconstruct
import Harness.Perm
import Harness.Sha2.Xpk16Start
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

/-- Stack region after the WOTS+ result is materialized. -/
def Used (sp out seed sigp : BitVec 64) (len hp : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (leaf : List (BitVec 8))
    (dp : BitVec 64) (capF : Nat) : SepProp :=
  memRegion sp 16 ∗
  ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 len) ∗
  ((sp + 24#64) ↦₆₄ sigp) ∗
  ((sp + 32#64) ↦₆₄ out) ∗
  memRegion (sp + 40#64) 4 ∗
  ((sp + 44#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
  ((sp + 48#64) ↦₆₄ seed) ∗
  ((sp + 56#64) ↦₆₄ tree) ∗
  ((sp + 64#64) ↦₆₄ (rev64 tree >>> 24)) ∗
  ((sp + 72#64) ↦₆₄ (rev64 tree >>> 40)) ∗
  ((sp + 80#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 8 16))) ∗
  ((sp + 88#64) ↦₆₄ 0#64) ∗
  ((sp + 96#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 16 16))) ∗
  ((sp + 104#64) ↦₆₄ 0#64) ∗
  ((sp + 112#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 24 16))) ∗
  ((sp + 120#64) ↦₆₄ 0#64) ∗
  ((sp + 128#64) ↦₆₄ (((be32 kp).extractLsb' 24 16) ++ ((be32 kp).extractLsb' 16 16) ++ ((be32 kp).extractLsb' 8 16) ++ ((be32 kp).extractLsb' 0 16))) ∗
  ((sp + 136#64) ↦₆₄ 0#64) ∗
  memRegion (sp + 144#64) 8 ∗
  ((sp + 152#64) ↦₆₄ BitVec.ofNat 64 (len / 16)) ∗
  memRegion (sp + 160#64) 4 ∗
  ((sp + 164#64) ↦₃₂ layer) ∗
  ((sp + 168#64) ↦ₛ leaf) ∗
  ((sp + 184#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
  ((sp + 192#64) ↦₆₄ dp) ∗
  ((sp + 200#64) ↦₆₄ 35#64) ∗
  memRegion (sp + 208#64) 2240 ∗
  memRegion (sp + 2448#64) 2048 ∗
  memRegion (sp + 4496#64) 28 ∗
  memRegion (sp + 4524#64) 4

/-- Only these words remain live at the entry to the authentication path. -/
def Live (sp out _seed sigp : BitVec 64) (len hp : Nat) (layer : BitVec 32) (_tree : BitVec 64) (_kp : BitVec 32) (leaf : List (BitVec 8)) : SepProp :=
  memRegion sp 16 ∗
  ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 len) ∗
  ((sp + 24#64) ↦₆₄ sigp) ∗
  ((sp + 32#64) ↦₆₄ out) ∗
  memRegion (sp + 40#64) 4 ∗
  ((sp + 44#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
  memRegion (sp + 48#64) 116 ∗
  ((sp + 164#64) ↦₃₂ layer) ∗
  ((sp + 168#64) ↦ₛ leaf) ∗
  memRegion (sp + 184#64) 4344

theorem shrink (sp out seed sigp : BitVec 64) (len hp : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (leaf : List (BitVec 8))
    (dp : BitVec 64) (capF : Nat) :
    Used sp out seed sigp len hp layer tree kp leaf dp capF ⊢
    Live sp out seed sigp len hp layer tree kp leaf := by
  rw [Used,Live,
    memRegion_split' (b := (sp + 48#64)) (N := 116) (n := 8) (k := 108)
      (b' := (sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 56#64)) (N := 108) (n := 8) (k := 100)
      (b' := (sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 64#64)) (N := 100) (n := 8) (k := 92)
      (b' := (sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 72#64)) (N := 92) (n := 8) (k := 84)
      (b' := (sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 80#64)) (N := 84) (n := 8) (k := 76)
      (b' := (sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 88#64)) (N := 76) (n := 8) (k := 68)
      (b' := (sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 96#64)) (N := 68) (n := 8) (k := 60)
      (b' := (sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 104#64)) (N := 60) (n := 8) (k := 52)
      (b' := (sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 112#64)) (N := 52) (n := 8) (k := 44)
      (b' := (sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 120#64)) (N := 44) (n := 8) (k := 36)
      (b' := (sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 128#64)) (N := 36) (n := 8) (k := 28)
      (b' := (sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 136#64)) (N := 28) (n := 8) (k := 20)
      (b' := (sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 144#64)) (N := 20) (n := 8) (k := 12)
      (b' := (sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 152#64)) (N := 12) (n := 8) (k := 4)
      (b' := (sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 184#64)) (N := 4344) (n := 8) (k := 4336)
      (b' := (sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 192#64)) (N := 4336) (n := 8) (k := 4328)
      (b' := (sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 200#64)) (N := 4328) (n := 8) (k := 4320)
      (b' := (sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 208#64)) (N := 4320) (n := 2240) (k := 2080)
      (b' := (sp + 2448#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 2448#64)) (N := 2080) (n := 2048) (k := 32)
      (b' := (sp + 4496#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 4496#64)) (N := 32) (n := 28) (k := 4)
      (b' := (sp + 4524#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  try simp only [sepConj_assoc]
  repeat' first | apply sepConj_mono | exact Entails.refl _ | apply pointsTo64_entails_memRegion


theorem release (sp out seed sigp : BitVec 64) (len hp : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (leaf : List (BitVec 8)) (h : leaf.length = 16) :
    Live sp out seed sigp len hp layer tree kp leaf ⊢ memRegion sp 4528 := by
  rw [Live,
    memRegion_split' (b := sp) (N := 4528) (n := 16) (k := 4512)
      (b' := (sp + 16#64)) rfl rfl (by decide),
    memRegion_split' (b := (sp + 16#64)) (N := 4512) (n := 8) (k := 4504)
      (b' := (sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 24#64)) (N := 4504) (n := 8) (k := 4496)
      (b' := (sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 32#64)) (N := 4496) (n := 8) (k := 4488)
      (b' := (sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 40#64)) (N := 4488) (n := 4) (k := 4484)
      (b' := (sp + 44#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 44#64)) (N := 4484) (n := 4) (k := 4480)
      (b' := (sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 48#64)) (N := 4480) (n := 116) (k := 4364)
      (b' := (sp + 164#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 164#64)) (N := 4364) (n := 4) (k := 4360)
      (b' := (sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 168#64)) (N := 4360) (n := 16) (k := 4344)
      (b' := (sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  try simp only [sepConj_assoc]
  repeat' first | apply sepConj_mono | exact Entails.refl _ | apply pointsTo64_entails_memRegion | apply pointsTo32_entails_memRegion | exact pointsToBytes_entails_memRegion_of_length h


theorem local_frame (sp : BitVec 64) :
    memRegion sp 4528 =
    (memRegion sp 16 ∗
       memRegion (sp + 16#64) 8 ∗
       memRegion (sp + 24#64) 8 ∗
       memRegion (sp + 32#64) 8 ∗
       memRegion (sp + 40#64) 4 ∗
       memRegion (sp + 44#64) 4 ∗
       memRegion (sp + 48#64) 8 ∗
       memRegion (sp + 56#64) 8 ∗
       memRegion (sp + 64#64) 8 ∗
       memRegion (sp + 72#64) 8 ∗
       memRegion (sp + 80#64) 8 ∗
       memRegion (sp + 88#64) 8 ∗
       memRegion (sp + 96#64) 8 ∗
       memRegion (sp + 104#64) 8 ∗
       memRegion (sp + 112#64) 8 ∗
       memRegion (sp + 120#64) 8 ∗
       memRegion (sp + 128#64) 8 ∗
       memRegion (sp + 136#64) 8 ∗
       memRegion (sp + 144#64) 8 ∗
       memRegion (sp + 152#64) 8 ∗
       memRegion (sp + 160#64) 4 ∗
       memRegion (sp + 164#64) 4 ∗
       memRegion (sp + 168#64) 16 ∗
       memRegion (sp + 184#64) 24 ∗
       memRegion (sp + 208#64) 4288 ∗
       memRegion (sp + 4496#64) 28 ∗
       memRegion (sp + 4524#64) 4) := by
  rw [memRegion_split' (b := sp) (N := 4528) (n := 16) (k := 4512)
      (b' := (sp + 16#64)) rfl rfl (by decide),
    memRegion_split' (b := (sp + 16#64)) (N := 4512) (n := 8) (k := 4504)
      (b' := (sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 24#64)) (N := 4504) (n := 8) (k := 4496)
      (b' := (sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 32#64)) (N := 4496) (n := 8) (k := 4488)
      (b' := (sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 40#64)) (N := 4488) (n := 4) (k := 4484)
      (b' := (sp + 44#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 44#64)) (N := 4484) (n := 4) (k := 4480)
      (b' := (sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 48#64)) (N := 4480) (n := 8) (k := 4472)
      (b' := (sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 56#64)) (N := 4472) (n := 8) (k := 4464)
      (b' := (sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 64#64)) (N := 4464) (n := 8) (k := 4456)
      (b' := (sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 72#64)) (N := 4456) (n := 8) (k := 4448)
      (b' := (sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 80#64)) (N := 4448) (n := 8) (k := 4440)
      (b' := (sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 88#64)) (N := 4440) (n := 8) (k := 4432)
      (b' := (sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 96#64)) (N := 4432) (n := 8) (k := 4424)
      (b' := (sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 104#64)) (N := 4424) (n := 8) (k := 4416)
      (b' := (sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 112#64)) (N := 4416) (n := 8) (k := 4408)
      (b' := (sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 120#64)) (N := 4408) (n := 8) (k := 4400)
      (b' := (sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 128#64)) (N := 4400) (n := 8) (k := 4392)
      (b' := (sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 136#64)) (N := 4392) (n := 8) (k := 4384)
      (b' := (sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 144#64)) (N := 4384) (n := 8) (k := 4376)
      (b' := (sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 152#64)) (N := 4376) (n := 8) (k := 4368)
      (b' := (sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 160#64)) (N := 4368) (n := 4) (k := 4364)
      (b' := (sp + 164#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 164#64)) (N := 4364) (n := 4) (k := 4360)
      (b' := (sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 168#64)) (N := 4360) (n := 16) (k := 4344)
      (b' := (sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 184#64)) (N := 4344) (n := 24) (k := 4320)
      (b' := (sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 208#64)) (N := 4320) (n := 4288) (k := 32)
      (b' := (sp + 4496#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 4496#64)) (N := 32) (n := 28) (k := 4)
      (b' := (sp + 4524#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]

theorem stack_layout (sp : BitVec 64) :
    stackFrameAt sp 9936 =
      (stackFrameAt sp 96 ∗ memRegion (sp - 4624#64) 4528 ∗ stackFrameAt (sp - 4624#64) skbFrame) := by
  rw [show 9936 = 96 + (4528 + 5312) from rfl,
      stackFrameAt_split sp 96 (4528 + 5312),stackFrameAt_split _ 4528 5312,
      stackFrameAt_eq_memRegion _ 4528]
  rw [show sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 4528 = sp - 4624#64 from by bv_omega]
  <;> try rfl

end Harness.Sha2.Xpk16
