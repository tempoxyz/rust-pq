import Harness.Sha2.Xpk32Code
import Harness.Sha2.Xpk32Math
import Harness.Sha2.Kg32Specs
import Harness.Perm
import Harness.Keep
import Harness.Shake.Xpk16Climb
import Harness.Sha2.Xpk32Space
import Harness.Sha2.Sha512FromFin
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Sha512FromBase
import Harness.Sha2.Sha512CompressOk
import Harness.Shake.Xmss24Chain
import Harness.Sha2.Xpk32Marshal
import Harness.Sha2.Xpk32Ascend
import Harness.Sha2.Xpk32Path
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
arm64_proof_prelude

open Harness.Sha2.ThashVals16

def Work (sp out seed _sigp : BitVec 64) (_len _hp : Nat) (layer : BitVec 32) (tree : BitVec 64) (_kp : BitVec 32) : SepProp :=
  memRegion sp 16 ∗
  ((sp + 16#64) ↦₆₄ out) ∗
  ((sp + 24#64) ↦₆₄ seed) ∗
  memRegion (sp + 32#64) 176 ∗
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
  memRegion (sp + 280#64) 4408

def workRest (sp out seed _sigp : BitVec 64) (_len _hp : Nat) (layer : BitVec 32) (tree : BitVec 64) (_kp : BitVec 32) : SepProp :=
  memRegion sp 16 ∗
  ((sp + 16#64) ↦₆₄ out) ∗
  ((sp + 24#64) ↦₆₄ seed) ∗
  memRegion (sp + 32#64) 4 ∗
  memRegion (sp + 36#64) 4 ∗
  memRegion (sp + 40#64) 8 ∗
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
  memRegion (sp + 160#64) 8 ∗
  memRegion (sp + 168#64) 8 ∗
  memRegion (sp + 176#64) 8 ∗
  memRegion (sp + 184#64) 8 ∗
  memRegion (sp + 192#64) 4 ∗
  memRegion (sp + 196#64) 12 ∗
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
  memRegion (sp + 280#64) 56 ∗
  memRegion (sp + 336#64) 128 ∗
  memRegion (sp + 464#64) 4160 ∗
  memRegion (sp + 4624#64) 64

theorem work_open (sp out seed sigp : BitVec 64) (len hp : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) :
    Work sp out seed sigp len hp layer tree kp = workRest sp out seed sigp len hp layer tree kp := by
  rw [Work,workRest,memRegion_split' (b := (sp + 32#64)) (N := 176) (n := 4) (k := 172)
      (b' := (sp + 36#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 36#64)) (N := 172) (n := 4) (k := 168)
      (b' := (sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 40#64)) (N := 168) (n := 8) (k := 160)
      (b' := (sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 48#64)) (N := 160) (n := 8) (k := 152)
      (b' := (sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 56#64)) (N := 152) (n := 8) (k := 144)
      (b' := (sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 64#64)) (N := 144) (n := 8) (k := 136)
      (b' := (sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 72#64)) (N := 136) (n := 8) (k := 128)
      (b' := (sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 80#64)) (N := 128) (n := 8) (k := 120)
      (b' := (sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 88#64)) (N := 120) (n := 8) (k := 112)
      (b' := (sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 96#64)) (N := 112) (n := 8) (k := 104)
      (b' := (sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 104#64)) (N := 104) (n := 8) (k := 96)
      (b' := (sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 112#64)) (N := 96) (n := 8) (k := 88)
      (b' := (sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 120#64)) (N := 88) (n := 8) (k := 80)
      (b' := (sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 128#64)) (N := 80) (n := 8) (k := 72)
      (b' := (sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 136#64)) (N := 72) (n := 8) (k := 64)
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
    memRegion_split' (b := (sp + 192#64)) (N := 16) (n := 4) (k := 12)
      (b' := (sp + 196#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 280#64)) (N := 4408) (n := 56) (k := 4352)
      (b' := (sp + 336#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 336#64)) (N := 4352) (n := 128) (k := 4224)
      (b' := (sp + 464#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 464#64)) (N := 4224) (n := 4160) (k := 64)
      (b' := (sp + 4624#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [sepConj_assoc]

theorem release_first (sp out seed sigp : BitVec 64) (len hp : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (leaf : List (BitVec 8)) (h : leaf.length = 32) :
    Live sp out seed sigp len hp layer tree kp leaf ⊢ Work sp out seed sigp len hp layer tree kp := by
  rw [Live,Work,
    memRegion_split' (b := (sp + 32#64)) (N := 176) (n := 72) (k := 104)
      (b' := (sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 104#64)) (N := 104) (n := 8) (k := 96)
      (b' := (sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 112#64)) (N := 96) (n := 8) (k := 88)
      (b' := (sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 120#64)) (N := 88) (n := 8) (k := 80)
      (b' := (sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 128#64)) (N := 80) (n := 4) (k := 76)
      (b' := (sp + 132#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 132#64)) (N := 76) (n := 4) (k := 72)
      (b' := (sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 136#64)) (N := 72) (n := 4) (k := 68)
      (b' := (sp + 140#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 280#64)) (N := 4408) (n := 32) (k := 4376)
      (b' := (sp + 312#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  try simp only [sepConj_assoc]
  repeat' first | apply sepConj_mono | exact Entails.refl _ | apply pointsTo64_entails_memRegion | apply pointsTo32_entails_memRegion | exact pointsToBytes_entails_memRegion_of_length h


theorem release_last (sp out seed sigp : BitVec 64) (len hp : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) :
    Work sp out seed sigp len hp layer tree kp ⊢ memRegion sp 4688 := by
  rw [Work,
    memRegion_split' (b := sp) (N := 4688) (n := 16) (k := 4672)
      (b' := (sp + 16#64)) rfl rfl (by decide),
    memRegion_split' (b := (sp + 16#64)) (N := 4672) (n := 8) (k := 4664)
      (b' := (sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 24#64)) (N := 4664) (n := 8) (k := 4656)
      (b' := (sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 32#64)) (N := 4656) (n := 176) (k := 4480)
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
      (b' := (sp + 280#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  try simp only [sepConj_assoc]
  repeat' first | apply sepConj_mono | exact Entails.refl _ | apply pointsTo64_entails_memRegion | apply pointsTo32_entails_memRegion


end Harness.Sha2.Xpk32
