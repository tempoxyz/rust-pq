/-
`fors_pk_from_sig::<24>`'s contract, `fpk24Spec`, and `fpk24_ok`: from the caller's stack frame
(1696 bytes: the saves, the 576-byte frame, the callees) to `out = finishRef …`.
-/
import Harness.Shake.Fpk24Spec
import Harness.Shake.Fpk16Ok
import Harness.Shake.Xpk16Core
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start24 Harness.Shake.Xmss24

namespace Harness.Shake.Fpk24

arm64_proof_prelude

open Harness.Alloc in
/-- `fors_pk_from_sig::<24>(out, a, K, sig, md, PK.seed, adrs)`: `x1 = a`, `x2 = K`, the
signature `sig` at `x3` (length `x4`), the digest at `x5` (length `x6`), the address pointer on
the stack. -/
def fpk24Spec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × BitVec 32 × BitVec 64 × BitVec 32 ×
    BitVec 32 × BitVec 32 × BitVec 32 × Nat × Nat × Nat) where
  pre := fun (out, md, sigp, seedp, adrsp, bytes, sig, seed, layer, tree, typ, kp, w2, w3, a, K, off0) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a ∧
      s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 K ∧ s0.readReg64 (.gpr 3#5) = sigp ∧
      s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 sig.length ∧ s0.readReg64 (.gpr 5#5) = md ∧
      s0.readReg64 (.gpr 6#5) = BitVec.ofNat 64 bytes.length ∧ s0.readReg64 (.gpr 7#5) = seedp ∧
      0 < a ∧ a < 24 ∧ 0 < K ∧ K < 2 ^ 20 ∧ off0 + 20 * K + 20 ≤ 0x1000000 ∧
      (a * K + 7) / 8 ≤ bytes.length ∧ bytes.length < 2 ^ 32 ∧ K * 2 ^ a ≤ 2 ^ 32 ∧
      24 * (K * (a + 1)) ≤ sig.length ∧ sig.length < 2 ^ 32 ∧ seed.length = 24⌝ ∗
    memRegion out 24 ∗ (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ (s0.sp ↦₆₄ adrsp) ∗
    At adrsp layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗ HeapAt off0 ∗
    stackFrameAt s0.sp 1696
  post := fun (out, md, sigp, seedp, adrsp, bytes, sig, seed, layer, tree, typ, kp, w2, w3, a, K, off0) s0 _ =>
    (out ↦ₛ Sponge.finishRef (rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).1
      (rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).2 24) ∗
    (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ (s0.sp ↦₆₄ adrsp) ∗
    At adrsp layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗
    (∃∗ off : Nat, ⌜off0 ≤ off ∧ off ≤ 0x1000000 ∧ off ≤ off0 + 24 * K + 48⌝ ∗
      memRegion (0x230000#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off) ∗
    stackFrameAt s0.sp 1696

/-- The saves and the frame, in the pieces the body uses. -/
theorem frame672 (sp : BitVec 64) : memRegion (sp - 672#64) 672 =
    (memRegion (sp - 672#64) 8 ∗
      memRegion (sp - 672#64 + 8#64) 8 ∗
      memRegion (sp - 672#64 + 16#64) 8 ∗
      memRegion (sp - 672#64 + 24#64) 8 ∗
      memRegion (sp - 672#64 + 32#64) 8 ∗
      memRegion (sp - 672#64 + 40#64) 8 ∗
      memRegion (sp - 672#64 + 48#64) 8 ∗
      memRegion (sp - 672#64 + 56#64) 8 ∗
      memRegion (sp - 672#64 + 64#64) 8 ∗
      memRegion (sp - 672#64 + 72#64) 8 ∗
      memRegion (sp - 672#64 + 80#64) 8 ∗
      memRegion (sp - 672#64 + 88#64) 8 ∗
      memRegion (sp - 672#64 + 96#64) 8 ∗
      memRegion (sp - 672#64 + 104#64) 8 ∗
      memRegion (sp - 672#64 + 112#64) 208 ∗
      memRegion (sp - 672#64 + 320#64) 8 ∗
      memRegion (sp - 672#64 + 328#64) 8 ∗
      memRegion (sp - 672#64 + 336#64) 8 ∗
      memRegion (sp - 672#64 + 344#64) 4 ∗
      memRegion (sp - 672#64 + 348#64) 180 ∗
      memRegion (sp - 672#64 + 528#64) 24 ∗
      memRegion (sp - 672#64 + 552#64) 24 ∗
      memRegion (sp - 672#64 + 576#64) 8 ∗
      memRegion (sp - 672#64 + 584#64) 8 ∗
      memRegion (sp - 672#64 + 592#64) 8 ∗
      memRegion (sp - 672#64 + 600#64) 8 ∗
      memRegion (sp - 672#64 + 608#64) 8 ∗
      memRegion (sp - 672#64 + 616#64) 8 ∗
      memRegion (sp - 672#64 + 624#64) 8 ∗
      memRegion (sp - 672#64 + 632#64) 8 ∗
      memRegion (sp - 672#64 + 640#64) 8 ∗
      memRegion (sp - 672#64 + 648#64) 8 ∗
      memRegion (sp - 672#64 + 656#64) 8 ∗
      memRegion (sp - 672#64 + 664#64) 8) := by
  rw [memRegion_split (sp - 672#64) 8 664 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 8#64) 8 656 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 16#64) 8 648 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 24#64) 8 640 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 32#64) 8 632 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 40#64) 8 624 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 48#64) 8 616 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 56#64) 8 608 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 64#64) 8 600 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 72#64) 8 592 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 80#64) 8 584 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 88#64) 8 576 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 96#64) 8 568 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 104#64) 8 560 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 112#64) 208 352 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 320#64) 8 344 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 328#64) 8 336 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 336#64) 8 328 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 344#64) 4 324 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 348#64) 180 144 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 528#64) 24 120 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 552#64) 24 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 576#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 584#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 592#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 600#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 608#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 616#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 624#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 632#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 640#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 648#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 656#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- The frame after the body, in the pieces it leaves. -/
theorem frame672post (sp : BitVec 64) : memRegion (sp - 672#64) 672 =
    (memRegion (sp - 672#64) 8 ∗
      memRegion (sp - 672#64 + 8#64) 8 ∗
      memRegion (sp - 672#64 + 16#64) 8 ∗
      memRegion (sp - 672#64 + 24#64) 8 ∗
      memRegion (sp - 672#64 + 32#64) 8 ∗
      memRegion (sp - 672#64 + 40#64) 8 ∗
      memRegion (sp - 672#64 + 48#64) 8 ∗
      memRegion (sp - 672#64 + 56#64) 8 ∗
      memRegion (sp - 672#64 + 64#64) 8 ∗
      memRegion (sp - 672#64 + 72#64) 8 ∗
      memRegion (sp - 672#64 + 80#64) 8 ∗
      memRegion (sp - 672#64 + 88#64) 8 ∗
      memRegion (sp - 672#64 + 96#64) 8 ∗
      memRegion (sp - 672#64 + 104#64) 8 ∗
      memRegion (sp - 672#64 + 112#64) 208 ∗
      memRegion (sp - 672#64 + 320#64) 208 ∗
      memRegion (sp - 672#64 + 528#64) 24 ∗
      memRegion (sp - 672#64 + 552#64) 24 ∗
      memRegion (sp - 672#64 + 576#64) 8 ∗
      memRegion (sp - 672#64 + 584#64) 8 ∗
      memRegion (sp - 672#64 + 592#64) 8 ∗
      memRegion (sp - 672#64 + 600#64) 8 ∗
      memRegion (sp - 672#64 + 608#64) 8 ∗
      memRegion (sp - 672#64 + 616#64) 8 ∗
      memRegion (sp - 672#64 + 624#64) 8 ∗
      memRegion (sp - 672#64 + 632#64) 8 ∗
      memRegion (sp - 672#64 + 640#64) 8 ∗
      memRegion (sp - 672#64 + 648#64) 8 ∗
      memRegion (sp - 672#64 + 656#64) 8 ∗
      memRegion (sp - 672#64 + 664#64) 8) := by
  rw [memRegion_split (sp - 672#64) 8 664 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 8#64) 8 656 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 16#64) 8 648 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 24#64) 8 640 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 32#64) 8 632 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 40#64) 8 624 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 48#64) 8 616 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 56#64) 8 608 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 64#64) 8 600 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 72#64) 8 592 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 80#64) 8 584 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 88#64) 8 576 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 96#64) 8 568 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 104#64) 8 560 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 112#64) 208 352 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 320#64) 208 144 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 528#64) 24 120 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 552#64) 24 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 576#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 584#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 592#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 600#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 608#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 616#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 624#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 632#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 640#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 648#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 672#64 + 656#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `fors_pk_from_sig::<24>` meets `fpk24Spec`, given `grow_one`, `start`, `thash`,
`thash_pair` and `memcpy`. -/
theorem fpk24_ok (hgo : subroutine_ok Harness.Text.textProg 0x218c24#64 Harness.Alloc.growOneSpec)
    (hs24 : subroutine_ok Harness.Text.textProg 0x22650c#64 start24Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x226720#64 Thash24.thash24Spec)
    (hpair : subroutine_ok Harness.Text.textProg 0x226880#64 ThashPair24.thashPair24Spec)
    (hmc : MemcpyOk) : subroutine_ok Harness.Text.textProg 0x22a994#64 fpk24Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, md, sigp, seedp, adrsp, bytes, sig, seed, layer, tree, typ, kp, w2, w3, a, K, off0⟩
    R s0 hpc hrun hpre hal
  simp only [fpk24Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, ha0, ha, hK0, hk20, hheap, hL, hbl, hKa, hsig,
    hsl, hseed⟩, hm⟩ := hpre
  rw [show stackFrameAt s0.sp 1696 = (stackFrameAt s0.sp 672 ∗ stackFrameAt (s0.sp - 672#64) 1024)
      from stackFrameAt_split s0.sp 672 1024,
    show stackFrameAt s0.sp 672 = memRegion (s0.sp - 672#64) 672 from stackFrameAt_eq_memRegion s0.sp 672,
    frame672, sf1024] at hm
  simp only [memRegion_eight, memRegion_four] at hm
  simp (config := { maxSteps := 4000000 }) only [sepExists_sepConj_left, sepExists_sepConj_right,
    satisfies_sepExists] at hm
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, hm⟩ := hm
  refine ⟨_, hm, ?_⟩
  -- the two node buffers as words
  refine sepWP_of_pre_eq ?_ (Xmss24.sepWP_mem24 (a := s0.sp - 672#64 + 528#64)
    (R := memRegion (s0.sp - 672#64 + 552#64) 24 ∗ memRegion out 24 ∗ (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ (s0.sp ↦₆₄ adrsp) ∗
      At adrsp layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗ Harness.Alloc.HeapAt off0 ∗
      (((s0.sp - 672#64) ↦₆₄ x29) ∗ ((s0.sp - 672#64 + 8#64) ↦₆₄ x28) ∗ ((s0.sp - 672#64 + 16#64) ↦₆₄ x27) ∗ ((s0.sp - 672#64 + 24#64) ↦₆₄ x26) ∗ ((s0.sp - 672#64 + 32#64) ↦₆₄ x25) ∗ ((s0.sp - 672#64 + 40#64) ↦₆₄ x24) ∗ ((s0.sp - 672#64 + 48#64) ↦₆₄ x23) ∗ ((s0.sp - 672#64 + 56#64) ↦₆₄ x22) ∗ ((s0.sp - 672#64 + 64#64) ↦₆₄ x21) ∗ ((s0.sp - 672#64 + 72#64) ↦₆₄ x20) ∗ ((s0.sp - 672#64 + 80#64) ↦₆₄ x19) ∗ ((s0.sp - 672#64 + 88#64) ↦₆₄ x18) ∗ ((s0.sp - 672#64 + 96#64) ↦₆₄ x17) ∗ ((s0.sp - 672#64 + 104#64) ↦₆₄ x16) ∗ memRegion (s0.sp - 672#64 + 112#64) 208 ∗ ((s0.sp - 672#64 + 320#64) ↦₆₄ x15) ∗ ((s0.sp - 672#64 + 328#64) ↦₆₄ x14) ∗ ((s0.sp - 672#64 + 336#64) ↦₆₄ x13) ∗ ((s0.sp - 672#64 + 344#64) ↦₃₂ x12) ∗ memRegion (s0.sp - 672#64 + 348#64) 180 ∗ ((s0.sp - 672#64 + 576#64) ↦₆₄ x11) ∗ ((s0.sp - 672#64 + 584#64) ↦₆₄ x10) ∗ ((s0.sp - 672#64 + 592#64) ↦₆₄ x9) ∗ ((s0.sp - 672#64 + 600#64) ↦₆₄ x8) ∗ ((s0.sp - 672#64 + 608#64) ↦₆₄ x7) ∗ ((s0.sp - 672#64 + 616#64) ↦₆₄ x6) ∗ ((s0.sp - 672#64 + 624#64) ↦₆₄ x5) ∗ ((s0.sp - 672#64 + 632#64) ↦₆₄ x4) ∗ ((s0.sp - 672#64 + 640#64) ↦₆₄ x3) ∗ ((s0.sp - 672#64 + 648#64) ↦₆₄ x2) ∗ ((s0.sp - 672#64 + 656#64) ↦₆₄ x1) ∗ ((s0.sp - 672#64 + 664#64) ↦₆₄ x0)) ∗
      stackFrameAt (s0.sp - 672#64) 112 ∗ stackFrameAt (s0.sp - 672#64 - 112#64) 64 ∗
      stackFrameAt (s0.sp - 672#64 - 176#64) 336 ∗ stackFrameAt (s0.sp - 672#64 - 512#64) 512) fun c0 c1 c2 => ?_)
  · ac_rfl
  refine sepWP_of_pre_eq ?_ (Xmss24.sepWP_mem24 (a := s0.sp - 672#64 + 552#64)
    (R := ((s0.sp - 672#64 + 528#64) ↦₆₄ c0) ∗ ((s0.sp - 672#64 + 528#64 + 8#64) ↦₆₄ c1) ∗ ((s0.sp - 672#64 + 528#64 + 16#64) ↦₆₄ c2) ∗ memRegion out 24 ∗ (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ (s0.sp ↦₆₄ adrsp) ∗
      At adrsp layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗ Harness.Alloc.HeapAt off0 ∗
      (((s0.sp - 672#64) ↦₆₄ x29) ∗ ((s0.sp - 672#64 + 8#64) ↦₆₄ x28) ∗ ((s0.sp - 672#64 + 16#64) ↦₆₄ x27) ∗ ((s0.sp - 672#64 + 24#64) ↦₆₄ x26) ∗ ((s0.sp - 672#64 + 32#64) ↦₆₄ x25) ∗ ((s0.sp - 672#64 + 40#64) ↦₆₄ x24) ∗ ((s0.sp - 672#64 + 48#64) ↦₆₄ x23) ∗ ((s0.sp - 672#64 + 56#64) ↦₆₄ x22) ∗ ((s0.sp - 672#64 + 64#64) ↦₆₄ x21) ∗ ((s0.sp - 672#64 + 72#64) ↦₆₄ x20) ∗ ((s0.sp - 672#64 + 80#64) ↦₆₄ x19) ∗ ((s0.sp - 672#64 + 88#64) ↦₆₄ x18) ∗ ((s0.sp - 672#64 + 96#64) ↦₆₄ x17) ∗ ((s0.sp - 672#64 + 104#64) ↦₆₄ x16) ∗ memRegion (s0.sp - 672#64 + 112#64) 208 ∗ ((s0.sp - 672#64 + 320#64) ↦₆₄ x15) ∗ ((s0.sp - 672#64 + 328#64) ↦₆₄ x14) ∗ ((s0.sp - 672#64 + 336#64) ↦₆₄ x13) ∗ ((s0.sp - 672#64 + 344#64) ↦₃₂ x12) ∗ memRegion (s0.sp - 672#64 + 348#64) 180 ∗ ((s0.sp - 672#64 + 576#64) ↦₆₄ x11) ∗ ((s0.sp - 672#64 + 584#64) ↦₆₄ x10) ∗ ((s0.sp - 672#64 + 592#64) ↦₆₄ x9) ∗ ((s0.sp - 672#64 + 600#64) ↦₆₄ x8) ∗ ((s0.sp - 672#64 + 608#64) ↦₆₄ x7) ∗ ((s0.sp - 672#64 + 616#64) ↦₆₄ x6) ∗ ((s0.sp - 672#64 + 624#64) ↦₆₄ x5) ∗ ((s0.sp - 672#64 + 632#64) ↦₆₄ x4) ∗ ((s0.sp - 672#64 + 640#64) ↦₆₄ x3) ∗ ((s0.sp - 672#64 + 648#64) ↦₆₄ x2) ∗ ((s0.sp - 672#64 + 656#64) ↦₆₄ x1) ∗ ((s0.sp - 672#64 + 664#64) ↦₆₄ x0)) ∗
      stackFrameAt (s0.sp - 672#64) 112 ∗ stackFrameAt (s0.sp - 672#64 - 112#64) 64 ∗
      stackFrameAt (s0.sp - 672#64 - 176#64) 336 ∗ stackFrameAt (s0.sp - 672#64 - 512#64) 512) fun d0 d1 d2 => ?_)
  · ac_rfl
  refine sepWP_of_pre_eq ?_ (body hgo hs24 hth hpair hmc s0 out md sigp seedp adrsp bytes sig seed
    (unpack64 c0 ++ unpack64 c1 ++ unpack64 c2) (unpack64 d0 ++ unpack64 d1 ++ unpack64 d2) layer typ kp w2 w3 tree a K off0
    x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 x23 x20 x19 x17 x16 x15 x14 x13
    x27 x26 x25 x24 x22 x21 x18 x12 ha0 ha hK0 hk20 hheap hL hbl hKa hsig hsl hseed
    (by simp [unpack64_length]) (by simp [unpack64_length])
    (((s0.sp - 672#64) ↦₆₄ x29) ∗ ((s0.sp - 672#64 + 8#64) ↦₆₄ x28)) _ hpc hrun hal hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 ?_)
  · rw [Xmss24.words3, Xmss24.words3, show s0.sp - 672#64 + 48#64 = s0.sp - 624#64 from by bv_omega, show s0.sp - 672#64 + 72#64 = s0.sp - 600#64 from by bv_omega, show s0.sp - 672#64 + 80#64 = s0.sp - 592#64 from by bv_omega, show s0.sp - 672#64 + 96#64 = s0.sp - 576#64 from by bv_omega, show s0.sp - 672#64 + 104#64 = s0.sp - 568#64 from by bv_omega, show s0.sp - 672#64 + 320#64 = s0.sp - 352#64 from by bv_omega, show s0.sp - 672#64 + 328#64 = s0.sp - 344#64 from by bv_omega, show s0.sp - 672#64 + 336#64 = s0.sp - 336#64 from by bv_omega, show s0.sp - 672#64 + 576#64 = s0.sp - 96#64 from by bv_omega, show s0.sp - 672#64 + 584#64 = s0.sp - 88#64 from by bv_omega, show s0.sp - 672#64 + 592#64 = s0.sp - 80#64 from by bv_omega, show s0.sp - 672#64 + 600#64 = s0.sp - 72#64 from by bv_omega, show s0.sp - 672#64 + 608#64 = s0.sp - 64#64 from by bv_omega, show s0.sp - 672#64 + 616#64 = s0.sp - 56#64 from by bv_omega, show s0.sp - 672#64 + 624#64 = s0.sp - 48#64 from by bv_omega, show s0.sp - 672#64 + 632#64 = s0.sp - 40#64 from by bv_omega, show s0.sp - 672#64 + 640#64 = s0.sp - 32#64 from by bv_omega, show s0.sp - 672#64 + 648#64 = s0.sp - 24#64 from by bv_omega, show s0.sp - 672#64 + 656#64 = s0.sp - 16#64 from by bv_omega, show s0.sp - 672#64 + 664#64 = s0.sp - 8#64 from by bv_omega]
    ac_rfl
  intro s' ptr cap g off r z hok hr hpc' hrun' hsp' r19 r20 r21 r22 r23 r24 r25 r26 r27 r28
    r29 hv'
  refine ⟨fun hmf => ?_, hsp', r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, hv'⟩
  simp only [fpk24Spec]
  have hdl : (Fpk16.digits bytes a K).length = K := Fpk16.b2bGo_length _ _ _ _ _ _
  have hoff : off0 ≤ off ∧ off ≤ 0x1000000 ∧ off ≤ off0 + 24 * K + 48 := by
    obtain ⟨h1, h2, h12, h3, ⟨_, _, h, _⟩ | ⟨_, _, h⟩⟩ := hok <;> omega
  have h1 := Satisfies.mono (sepConj_mono_left (Entails.trans (Entails.of_eq (by ac_rfl : _ =
      (((ptr ↦ₛ Fpk16.enc (Fpk16.digits bytes a K)) ∗ memRegion (ptr + BitVec.ofNat 64 (4 * K)) (4 * cap - 4 * K) ∗
        memRegion (0x230000#64 + BitVec.ofNat 64 off0) g) ∗ (((s0.sp - 672#64 + 528#64) ↦ₛ r) ∗
        (((s0.sp - 672#64 + 552#64) ↦ₛ Sponge.finishRef (rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).1 (rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).2 24) ∗ (Xmss16.Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5))
          (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5))
          (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5))
          (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) ∗
        (out ↦ₛ Sponge.finishRef (rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).1 (rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a K) a K).2 24) ∗
        ((s0.sp - 672#64 + 16#64) ↦₆₄ out) ∗ ((s0.sp - 672#64 + 24#64) ↦₆₄ BitVec.ofNat 64 a) ∗
        ((s0.sp - 672#64 + 32#64) ↦₆₄ BitVec.ofNat 64 (24 * (a + 1))) ∗
        ((s0.sp - 672#64 + 40#64) ↦₆₄ BitVec.ofNat 64 (a + 1)) ∗ ((s0.sp - 672#64 + 48#64) ↦₆₄ ptr) ∗
        ((s0.sp - 672#64 + 56#64) ↦₆₄ z) ∗ ((s0.sp - 672#64 + 64#64) ↦₆₄ BitVec.ofNat 64 (24 * (K * (a + 1)) + 24)) ∗
        ((s0.sp - 672#64 + 72#64) ↦₆₄ BitVec.ofNat 64 K) ∗ ((s0.sp - 672#64 + 80#64) ↦₆₄ sigp) ∗
        ((s0.sp - 672#64 + 88#64) ↦₆₄ tree) ∗
        ((s0.sp - 672#64 + 96#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ ((s0.sp - 672#64 + 104#64) ↦₆₄ seedp) ∗
        memRegion (s0.sp - 672#64 + 112#64) 208 ∗
        memRegion (s0.sp - 672#64 + 320#64) 208 ∗ (s0.sp ↦₆₄ adrsp) ∗ At adrsp layer tree typ kp w2 w3 ∗
        (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗
        Harness.Alloc.HeapAt off ∗ stackFrameAt (s0.sp - 672#64) 112 ∗ stackFrameAt (s0.sp - 672#64 - 112#64) 64 ∗
        stackFrameAt (s0.sp - 672#64 - 176#64) 336 ∗ stackFrameAt (s0.sp - 672#64 - 512#64) 512 ∗
        ((s0.sp - 672#64) ↦₆₄ x29) ∗ ((s0.sp - 672#64 + 8#64) ↦₆₄ x28)))))))
    (sepConj_mono (Fpk16.vec_free ptr _ K cap off0 g off hdl hok)
      (sepConj_mono (pointsToBytes_entails_memRegion_of_length hr)
        (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length (Xpk16.finishRef_length _ _ _))))))) hmf
  clear hmf
  refine Satisfies.mono (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (Entails.trans (Entails.pure_right hoff (Entails.refl _))
          (Entails.sepExists_intro (P := fun off' : Nat => ⌜off0 ≤ off' ∧ off' ≤ 0x1000000 ∧ off' ≤ off0 + 24 * K + 48⌝ ∗
            memRegion (0x230000#64 + BitVec.ofNat 64 off0) (off' - off0) ∗ Harness.Alloc.HeapAt off') off))))))))))))
    ?_
  rw [show stackFrameAt s0.sp 1696 = (stackFrameAt s0.sp 672 ∗ stackFrameAt (s0.sp - 672#64) 1024)
      from stackFrameAt_split s0.sp 672 1024,
    show stackFrameAt s0.sp 672 = memRegion (s0.sp - 672#64) 672 from stackFrameAt_eq_memRegion s0.sp 672,
    frame672post, sf1024]
  simp only [Xmss16.Saved] at h1
  rw [show s0.sp - 96#64 = s0.sp - 672#64 + 576#64 from by bv_omega, show s0.sp - 88#64 = s0.sp - 672#64 + 584#64 from by bv_omega, show s0.sp - 80#64 = s0.sp - 672#64 + 592#64 from by bv_omega, show s0.sp - 72#64 = s0.sp - 672#64 + 600#64 from by bv_omega, show s0.sp - 64#64 = s0.sp - 672#64 + 608#64 from by bv_omega, show s0.sp - 56#64 = s0.sp - 672#64 + 616#64 from by bv_omega, show s0.sp - 48#64 = s0.sp - 672#64 + 624#64 from by bv_omega, show s0.sp - 40#64 = s0.sp - 672#64 + 632#64 from by bv_omega, show s0.sp - 32#64 = s0.sp - 672#64 + 640#64 from by bv_omega, show s0.sp - 24#64 = s0.sp - 672#64 + 648#64 from by bv_omega, show s0.sp - 16#64 = s0.sp - 672#64 + 656#64 from by bv_omega, show s0.sp - 8#64 = s0.sp - 672#64 + 664#64 from by bv_omega] at h1
  sep_entail

end Harness.Shake.Fpk24
