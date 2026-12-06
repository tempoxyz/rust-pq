/-
`wdig16_ok`: `wots_digits::<16>(out, msg)` returns the 35 FIPS 205 digits of a 16-byte message
(`wdig`, which is `Spec.wotsDigits` by `wotsDigits_eq`) in a `Vec<u32>` on the bump arena.
-/
import Harness.Shake.WDig16Pro
import Harness.Shake.WDig16Glue
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Fpk16 Harness.Alloc

namespace Harness.Shake.WDig16

arm64_proof_prelude

/-- `wots_digits::<16>(out, msg)`: `x0` the `Vec` return slot, `x1` the 16 message bytes. The
digits go to a buffer at `pOff` in the arena (after `grow_one`'s and `reserve`'s garbage);
everything else the call takes from the arena is returned as plain memory. -/
def wdig16Spec : Spec (BitVec 64 × BitVec 64 × List (BitVec 8) × Nat) where
  pre := fun (out, msgp, msg, off0) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = msgp ∧ msg.length = 16 ∧
      off0 + 1200 ≤ 0x1000000⌝ ∗
    memRegion out 24 ∗ (msgp ↦ₛ msg) ∗ HeapAt off0 ∗ stackFrameAt s0.sp 352
  post := fun (out, msgp, msg, off0) s0 _ =>
    ∃∗ capF : Nat, ∃∗ pOff : Nat, ∃∗ off : Nat,
      ⌜off0 ≤ pOff ∧ pOff + 140 ≤ off ∧ off ≤ 0x1000000 ∧ off ≤ off0 + 1200⌝ ∗
      ((out ↦₆₄ BitVec.ofNat 64 capF) ∗ ((out + 8#64) ↦₆₄ (0x230000#64 + BitVec.ofNat 64 pOff)) ∗
      ((out + 16#64) ↦₆₄ 35#64) ∗
      memRegion (0x230000#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
      ((0x230000#64 + BitVec.ofNat 64 pOff) ↦ₛ enc (wdig msg)) ∗
      memRegion (0x230000#64 + BitVec.ofNat 64 (pOff + 140)) (off - (pOff + 140)) ∗
      HeapAt off ∗ (msgp ↦ₛ msg) ∗ stackFrameAt s0.sp 352)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `wots_digits::<16>` meets `wdig16Spec`, given `grow_one` and `do_reserve_and_handle`. -/
theorem wdig16_ok (hgo : subroutine_ok Harness.Text.textProg 0x218c24#64 growOneSpec)
    (hdr : subroutine_ok Harness.Text.textProg 0x218c88#64 doReserveSpec) :
    subroutine_ok Harness.Text.textProg 0x219618#64 wdig16Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, msgp, msg, off0⟩ R s0 hpc hrun hpre hal
  simp only [wdig16Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hl, hheap⟩, hm⟩ := hpre
  rw [show stackFrameAt s0.sp 352 = (stackFrameAt s0.sp 240 ∗ stackFrameAt (s0.sp - 240#64) 112)
      from stackFrameAt_split s0.sp 240 112,
    stackFrameAt_eq_memRegion s0.sp 240, frame240, region128, vec24 out] at hm
  simp only [memRegion_eight] at hm
  simp (config := { maxSteps := 4000000 }) only [sepExists_sepConj_left, sepExists_sepConj_right,
    satisfies_sepExists] at hm
  obtain ⟨a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, a0, z15, z14, z13, z12, z11, z10, z9, z8, z7, z6, z5, z4, z3, z2, z1, z0, w0, w1, w2, hm⟩ := hm
  refine ⟨_, hm, ?_⟩
  refine sepWP_of_pre_eq ?_ (pro s0 out msgp a3 a4 a5 a6 a8 a9 a10 a11 a12 a13
    (((s0.sp - 240#64) ↦₆₄ z0) ∗ ((s0.sp - 240#64 + 8#64) ↦₆₄ z1) ∗ ((s0.sp - 240#64 + 16#64) ↦₆₄ z2) ∗ ((s0.sp - 240#64 + 24#64) ↦₆₄ z3) ∗ ((s0.sp - 240#64 + 32#64) ↦₆₄ z4) ∗ ((s0.sp - 240#64 + 40#64) ↦₆₄ z5) ∗ ((s0.sp - 240#64 + 48#64) ↦₆₄ z6) ∗ ((s0.sp - 240#64 + 56#64) ↦₆₄ z7) ∗ ((s0.sp - 240#64 + 64#64) ↦₆₄ z8) ∗ ((s0.sp - 240#64 + 72#64) ↦₆₄ z9) ∗ ((s0.sp - 240#64 + 80#64) ↦₆₄ z10) ∗ ((s0.sp - 240#64 + 88#64) ↦₆₄ z11) ∗ ((s0.sp - 240#64 + 96#64) ↦₆₄ z12) ∗ ((s0.sp - 240#64 + 104#64) ↦₆₄ z13) ∗ ((s0.sp - 240#64 + 112#64) ↦₆₄ z14) ∗ ((s0.sp - 240#64 + 120#64) ↦₆₄ z15) ∗ ((s0.sp - 240#64 + 128#64) ↦₆₄ a0) ∗ ((s0.sp - 240#64 + 136#64) ↦₆₄ a1) ∗ ((s0.sp - 240#64 + 144#64) ↦₆₄ a2) ∗ ((s0.sp - 240#64 + 184#64) ↦₆₄ a7) ∗ (out ↦₆₄ w0) ∗ ((out + 8#64) ↦₆₄ w1) ∗ ((out + 16#64) ↦₆₄ w2) ∗ (msgp ↦ₛ msg) ∗ HeapAt off0 ∗ stackFrameAt (s0.sp - 240#64) 112) _ _ hpc hrun hal hx0 hx1 ?_)
  · ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h8 h19 h20 h21 h22 h23 h24 hk1
  refine sepWP_of_pre_eq ?_ (loop hgo msgp msg off0 hl (by omega) 16 0 0 s1 4#64 0#64 0 0 off0
    (((s0.sp - 240#64 + 176#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 240#64 + 192#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗ ((s0.sp - 240#64 + 200#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗ ((s0.sp - 240#64 + 208#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗ ((s0.sp - 240#64 + 216#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗ ((s0.sp - 240#64 + 224#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ ((s0.sp - 240#64 + 232#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗ ((s0.sp - 240#64) ↦₆₄ z0) ∗ ((s0.sp - 240#64 + 8#64) ↦₆₄ z1) ∗ ((s0.sp - 240#64 + 16#64) ↦₆₄ z2) ∗ ((s0.sp - 240#64 + 24#64) ↦₆₄ z3) ∗ ((s0.sp - 240#64 + 32#64) ↦₆₄ z4) ∗ ((s0.sp - 240#64 + 40#64) ↦₆₄ z5) ∗ ((s0.sp - 240#64 + 48#64) ↦₆₄ z6) ∗ ((s0.sp - 240#64 + 56#64) ↦₆₄ z7) ∗ ((s0.sp - 240#64 + 64#64) ↦₆₄ z8) ∗ ((s0.sp - 240#64 + 72#64) ↦₆₄ z9) ∗ ((s0.sp - 240#64 + 80#64) ↦₆₄ z10) ∗ ((s0.sp - 240#64 + 88#64) ↦₆₄ z11) ∗ ((s0.sp - 240#64 + 96#64) ↦₆₄ z12) ∗ ((s0.sp - 240#64 + 104#64) ↦₆₄ z13) ∗ ((s0.sp - 240#64 + 112#64) ↦₆₄ z14) ∗ ((s0.sp - 240#64 + 120#64) ↦₆₄ z15) ∗ ((s0.sp - 240#64 + 128#64) ↦₆₄ a0) ∗ ((s0.sp - 240#64 + 136#64) ↦₆₄ a1) ∗ ((s0.sp - 240#64 + 144#64) ↦₆₄ a2) ∗ ((s0.sp - 240#64 + 184#64) ↦₆₄ a7) ∗ (out ↦₆₄ w0) ∗ ((out + 8#64) ↦₆₄ w1) ∗ ((out + 16#64) ↦₆₄ w2)) _ _ (by omega) (by omega) (by decide)
    ⟨⟨by omega, by omega, by omega, by omega, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩, by omega⟩ hpc1 hrun1 hal1 h8 h20 h21
    h22 h23 h24 ?_)
  · simp only [VM, List.take_zero, digs, List.flatMap_nil, enc, pointsToBytes_nil, List.length_nil,
      Nat.mul_zero, Nat.sub_zero, memRegion_zero, sepConj_emp, emp_sepConj, hsp1, BitVec.add_assoc,
      BitVec.reduceAdd]
    ac_rfl
  intro s2 ptr cap g off hvb hpc2 hrun2 hal2 hsp2 h8' hk2
  obtain ⟨⟨h32, hcb0, hoff12, hoffle, hcase⟩, hcb⟩ := hvb
  obtain ⟨hp, ho⟩ : ptr = 0x230000#64 + BitVec.ofNat 64 (off0 + g) ∧ off = off0 + g + 4 * cap := by
    rcases hcase with ⟨hc, -⟩ | ⟨-, hp, ho⟩
    · omega
    · exact ⟨hp, ho⟩
  have hdl : (digs msg).length = 32 := by rw [digs_length, hl]
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, hd⟩ := list32 _ hdl
  have hsum : (digs msg).sum = d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 + d9 + d10 + d11 + d12 + d13 + d14 + d15 + d16 + d17 + d18 + d19 + d20 + d21 + d22 + d23 + d24 + d25 + d26 + d27 + d28 + d29 + d30 + d31 := by rw [hd, sum_list32]
  have hS : d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 + d9 + d10 + d11 + d12 + d13 + d14 + d15 + d16 + d17 + d18 + d19 + d20 + d21 + d22 + d23 + d24 + d25 + d26 + d27 + d28 + d29 + d30 + d31 ≤ 480 := by
    have := sum_le _ (digs_le msg); rw [hdl] at this; omega
  have hE : ∀ q : BitVec 64, (q ↦ₛ enc (digs msg)) = Digs q (BitVec.ofNat 32 d0) (BitVec.ofNat 32 d1) (BitVec.ofNat 32 d2) (BitVec.ofNat 32 d3) (BitVec.ofNat 32 d4) (BitVec.ofNat 32 d5) (BitVec.ofNat 32 d6) (BitVec.ofNat 32 d7) (BitVec.ofNat 32 d8) (BitVec.ofNat 32 d9) (BitVec.ofNat 32 d10) (BitVec.ofNat 32 d11) (BitVec.ofNat 32 d12) (BitVec.ofNat 32 d13) (BitVec.ofNat 32 d14) (BitVec.ofNat 32 d15) (BitVec.ofNat 32 d16) (BitVec.ofNat 32 d17) (BitVec.ofNat 32 d18) (BitVec.ofNat 32 d19) (BitVec.ofNat 32 d20) (BitVec.ofNat 32 d21) (BitVec.ofNat 32 d22) (BitVec.ofNat 32 d23) (BitVec.ofNat 32 d24) (BitVec.ofNat 32 d25) (BitVec.ofNat 32 d26) (BitVec.ofNat 32 d27) (BitVec.ofNat 32 d28) (BitVec.ofNat 32 d29) (BitVec.ofNat 32 d30) (BitVec.ofNat 32 d31) := fun q => by rw [hd, enc32]
  refine sepWP_of_pre_eq ?_ (block s2 ptr a0 a1 a2 cap (BitVec.ofNat 32 d0) (BitVec.ofNat 32 d1) (BitVec.ofNat 32 d2) (BitVec.ofNat 32 d3) (BitVec.ofNat 32 d4) (BitVec.ofNat 32 d5) (BitVec.ofNat 32 d6) (BitVec.ofNat 32 d7) (BitVec.ofNat 32 d8) (BitVec.ofNat 32 d9) (BitVec.ofNat 32 d10) (BitVec.ofNat 32 d11) (BitVec.ofNat 32 d12) (BitVec.ofNat 32 d13) (BitVec.ofNat 32 d14) (BitVec.ofNat 32 d15) (BitVec.ofNat 32 d16) (BitVec.ofNat 32 d17) (BitVec.ofNat 32 d18) (BitVec.ofNat 32 d19) (BitVec.ofNat 32 d20) (BitVec.ofNat 32 d21) (BitVec.ofNat 32 d22) (BitVec.ofNat 32 d23) (BitVec.ofNat 32 d24) (BitVec.ofNat 32 d25) (BitVec.ofNat 32 d26) (BitVec.ofNat 32 d27) (BitVec.ofNat 32 d28) (BitVec.ofNat 32 d29) (BitVec.ofNat 32 d30) (BitVec.ofNat 32 d31) z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15
    (memRegion (ptr + BitVec.ofNat 64 128) (4 * cap - 128) ∗ memRegion (0x230000#64 + BitVec.ofNat 64 off0) g ∗ HeapAt off ∗ stackFrameAt (s0.sp - 240#64) 112 ∗ (msgp ↦ₛ msg) ∗ ((s0.sp - 240#64 + 176#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 240#64 + 192#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗ ((s0.sp - 240#64 + 200#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗ ((s0.sp - 240#64 + 208#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗ ((s0.sp - 240#64 + 216#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗ ((s0.sp - 240#64 + 224#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ ((s0.sp - 240#64 + 232#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗ ((s0.sp - 240#64 + 184#64) ↦₆₄ a7) ∗ (out ↦₆₄ w0) ∗ ((out + 8#64) ↦₆₄ w1) ∗ ((out + 16#64) ↦₆₄ w2)) _ _ hpc2 hrun2 hal2 ?_)
  · simp only [VM, hdl, hE, hsp2, hsp1, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 hx0 hx20 hx21 hk3
  rw [sum32, cs64 _ hS] at hx20 hx21
  rw [cs21 _ (by omega)] at hx21
  obtain ⟨X, hXd⟩ : ∃ X, X = 16 * (480 - (d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 + d9 + d10 + d11 + d12 + d13 + d14 + d15 + d16 + d17 + d18 + d19 + d20 + d21 + d22 + d23 + d24 + d25 + d26 + d27 + d28 + d29 + d30 + d31)) := ⟨_, rfl⟩
  rw [← hXd] at hx20 hx21
  have hW : wdig msg = digs msg ++ [(X >>> 12) % 16, (X >>> 8) % 16, (X >>> 4) % 16] := by
    simp only [wdig, csumX, hsum, hXd]
  refine sepWP_of_pre_eq ?_ (tail1 hgo s3 ptr cap off X (by omega) (by omega)
    (by have := r4_bounds off; omega) h32 (by omega) (Digs ptr (BitVec.ofNat 32 d0) (BitVec.ofNat 32 d1) (BitVec.ofNat 32 d2) (BitVec.ofNat 32 d3) (BitVec.ofNat 32 d4) (BitVec.ofNat 32 d5) (BitVec.ofNat 32 d6) (BitVec.ofNat 32 d7) (BitVec.ofNat 32 d8) (BitVec.ofNat 32 d9) (BitVec.ofNat 32 d10) (BitVec.ofNat 32 d11) (BitVec.ofNat 32 d12) (BitVec.ofNat 32 d13) (BitVec.ofNat 32 d14) (BitVec.ofNat 32 d15) (BitVec.ofNat 32 d16) (BitVec.ofNat 32 d17) (BitVec.ofNat 32 d18) (BitVec.ofNat 32 d19) (BitVec.ofNat 32 d20) (BitVec.ofNat 32 d21) (BitVec.ofNat 32 d22) (BitVec.ofNat 32 d23) (BitVec.ofNat 32 d24) (BitVec.ofNat 32 d25) (BitVec.ofNat 32 d26) (BitVec.ofNat 32 d27) (BitVec.ofNat 32 d28) (BitVec.ofNat 32 d29) (BitVec.ofNat 32 d30) (BitVec.ofNat 32 d31) ∗ memRegion (s0.sp - 240#64) 128 ∗ memRegion (ptr + BitVec.ofNat 64 128) (4 * cap - 128) ∗ memRegion (0x230000#64 + BitVec.ofNat 64 off0) g ∗ (msgp ↦ₛ msg) ∗ ((s0.sp - 240#64 + 176#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 240#64 + 192#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗ ((s0.sp - 240#64 + 200#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗ ((s0.sp - 240#64 + 208#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗ ((s0.sp - 240#64 + 216#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗ ((s0.sp - 240#64 + 224#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ ((s0.sp - 240#64 + 232#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗ ((s0.sp - 240#64 + 184#64) ↦₆₄ a7) ∗ (out ↦₆₄ w0) ∗ ((out + 8#64) ↦₆₄ w1) ∗ ((out + 16#64) ↦₆₄ w2)) _ _ hpc3 hrun3 hal3 (by rw [hx0, hsp3]) hx20 hx21 ?_)
  · simp only [hsp3, hsp2, hsp1, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 hx1 hx20' hk4
  have hx19 : s4.readReg64 (.gpr 19#5) = out := by
    rw [hk4.1 19#5 (by simp), hk3.1 19#5 (by simp), hk2.1 19#5 (by simp), h19]
  have hr1 := r4_bounds off
  have hr2 := r4_bounds (r4 off + 16)
  have hr3 := rnc_bounds cap
  by_cases hres : cap - 32 ≤ 2
  · simp only [hres, ↓reduceIte] at hpc4
    refine sepWP_of_pre_eq ?_ (tail2 hdr s4 ptr (digs msg) cap (r4 off + 16) hdl h32 (by omega) (by omega)
      (by omega) ((newPtr off ↦₃₂ BitVec.ofNat 32 ((X >>> 12) % 16)) ∗ ((newPtr off + 4#64) ↦₃₂ BitVec.ofNat 32 ((X >>> 8) % 16)) ∗ ((newPtr off + 8#64) ↦₃₂ BitVec.ofNat 32 ((X >>> 4) % 16)) ∗ memRegion (newPtr off + 12#64) 4 ∗ ((s0.sp - 240#64 + 152#64) ↦₆₄ 4#64) ∗ ((s0.sp - 240#64 + 160#64) ↦₆₄ newPtr off) ∗ ((s0.sp - 240#64 + 168#64) ↦₆₄ 2#64) ∗ memRegion (0x230000#64 + BitVec.ofNat 64 off) (r4 off - off) ∗ memRegion (s0.sp - 240#64) 128 ∗ memRegion (0x230000#64 + BitVec.ofNat 64 off0) g ∗ (msgp ↦ₛ msg) ∗ ((s0.sp - 240#64 + 176#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 240#64 + 184#64) ↦₆₄ a7) ∗ ((s0.sp - 240#64 + 192#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗ ((s0.sp - 240#64 + 200#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗ ((s0.sp - 240#64 + 208#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗ ((s0.sp - 240#64 + 216#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗ ((s0.sp - 240#64 + 224#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ ((s0.sp - 240#64 + 232#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗ (out ↦₆₄ w0) ∗ ((out + 8#64) ↦₆₄ w1) ∗ ((out + 16#64) ↦₆₄ w2)) _ _ hpc4 hrun4 hal4 hx1 ?_)
    · simp only [hE, hdl, hsp4, hsp3, hsp2, hsp1, Nat.reduceMul]
      ac_rfl
    intro s5 hpc5 hrun5 hal5 hsp5 hx1' hk5
    refine sepWP_of_pre_eq ?_ (tail3 s5 out (newPtr (r4 off + 16)) (newPtr off) w0 w1 w2 (digs msg) (rnc 32 3 cap) ((X >>> 12) % 16) ((X >>> 8) % 16) ((X >>> 4) % 16)
      (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 30#5)) a7 hdl (by omega) (by omega)
      (memRegion ptr (4 * cap) ∗ memRegion (0x230000#64 + BitVec.ofNat 64 (r4 off + 16)) (r4 (r4 off + 16) - (r4 off + 16)) ∗ HeapAt (r4 (r4 off + 16) + 4 * rnc 32 3 cap) ∗ stackFrameAt (s0.sp - 240#64) 112 ∗ ((s0.sp - 240#64 + 144#64) ↦₆₄ 32#64) ∗ memRegion (newPtr off + 12#64) 4 ∗ ((s0.sp - 240#64 + 152#64) ↦₆₄ 4#64) ∗ ((s0.sp - 240#64 + 160#64) ↦₆₄ newPtr off) ∗ ((s0.sp - 240#64 + 168#64) ↦₆₄ 2#64) ∗ memRegion (0x230000#64 + BitVec.ofNat 64 off) (r4 off - off) ∗ memRegion (s0.sp - 240#64) 128 ∗ memRegion (0x230000#64 + BitVec.ofNat 64 off0) g ∗ (msgp ↦ₛ msg)) _ hpc5 hrun5 hal5 hx1' (by rw [hk5.1 19#5 (by simp), hx19])
      (by rw [hk5.1 20#5 (by simp), hx20']) ?_)
    · simp only [Sv, hdl, hsp5, hsp4, hsp3, hsp2, hsp1, Nat.reduceMul]
      rw [show s0.sp - 240#64 + 240#64 - 64#64 = (s0.sp - 240#64 + 176#64) from by bv_omega]
      rw [show s0.sp - 240#64 + 240#64 - 56#64 = (s0.sp - 240#64 + 184#64) from by bv_omega]
      rw [show s0.sp - 240#64 + 240#64 - 48#64 = (s0.sp - 240#64 + 192#64) from by bv_omega]
      rw [show s0.sp - 240#64 + 240#64 - 40#64 = (s0.sp - 240#64 + 200#64) from by bv_omega]
      rw [show s0.sp - 240#64 + 240#64 - 32#64 = (s0.sp - 240#64 + 208#64) from by bv_omega]
      rw [show s0.sp - 240#64 + 240#64 - 24#64 = (s0.sp - 240#64 + 216#64) from by bv_omega]
      rw [show s0.sp - 240#64 + 240#64 - 16#64 = (s0.sp - 240#64 + 224#64) from by bv_omega]
      rw [show s0.sp - 240#64 + 240#64 - 8#64 = (s0.sp - 240#64 + 232#64) from by bv_omega]
      ac_rfl
    intro s' hpc' hrun' hsp' r19 r20 r21 r22 r23 r24 hk' hv'
    refine ⟨fun hmf => ?_, ?_, ?_⟩
    · simp only [Sv, hsp5, hsp4, hsp3, hsp2, hsp1] at hmf
      rw [show s0.sp - 240#64 + 240#64 - 64#64 = (s0.sp - 240#64 + 176#64) from by bv_omega] at hmf
      rw [show s0.sp - 240#64 + 240#64 - 56#64 = (s0.sp - 240#64 + 184#64) from by bv_omega] at hmf
      rw [show s0.sp - 240#64 + 240#64 - 48#64 = (s0.sp - 240#64 + 192#64) from by bv_omega] at hmf
      rw [show s0.sp - 240#64 + 240#64 - 40#64 = (s0.sp - 240#64 + 200#64) from by bv_omega] at hmf
      rw [show s0.sp - 240#64 + 240#64 - 32#64 = (s0.sp - 240#64 + 208#64) from by bv_omega] at hmf
      rw [show s0.sp - 240#64 + 240#64 - 24#64 = (s0.sp - 240#64 + 216#64) from by bv_omega] at hmf
      rw [show s0.sp - 240#64 + 240#64 - 16#64 = (s0.sp - 240#64 + 224#64) from by bv_omega] at hmf
      rw [show s0.sp - 240#64 + 240#64 - 8#64 = (s0.sp - 240#64 + 232#64) from by bv_omega] at hmf
      simp only [wdig16Spec, hW]
      simp only [sepExists_sepConj_left, satisfies_sepExists]
      refine ⟨rnc 32 3 cap, r4 (r4 (off0 + g + 4 * cap) + 16), r4 (r4 (off0 + g + 4 * cap) + 16) + 4 * rnc 32 3 cap, ?_⟩
      rw [sepConj_assoc, satisfies_pure_sepConj]
      subst hp ho
      refine ⟨⟨(by omega), (by omega), (by omega), (by omega)⟩, ?_⟩
      refine Satisfies.mono (sepConj_mono_left ?_) hmf
      simp only [newPtr]
      sep_frame_apply entails_frame_left (frame_close s0.sp (BitVec.ofNat 64 (rnc 32 3 cap)) (0x230000#64 + BitVec.ofNat 64 (r4 (r4 (off0 + g + 4 * cap) + 16))) 32#64 4#64 (0x230000#64 + BitVec.ofNat 64 (r4 (off0 + g + 4 * cap))) 2#64 (s0.readReg64 (.gpr 30#5)) a7 (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)))
      sep_frame_apply entails_frame_left (cells16' (r4 (off0 + g + 4 * cap)) _ _ _ (by omega))
      sep_frame_apply entails_frame_left (Entails.of_eq (vec_tail (r4 (r4 (off0 + g + 4 * cap) + 16)) (rnc 32 3 cap) (by omega) (by omega)))
      sep_frame_apply entails_frame_left (Entails.of_eq (junk_at off0 g))
      sep_frame_apply entails_frame_left (Entails.of_eq (junk_at (off0 + g) (4 * cap)))
      sep_frame_apply entails_frame_left (Entails.of_eq (heap_merge off0 (off0 + g) (off0 + g + 4 * cap) (by omega) (by omega) (by omega)))
      sep_frame_apply entails_frame_left (Entails.of_eq (heap_merge off0 (off0 + g + 4 * cap) (r4 (off0 + g + 4 * cap)) (by omega) (by omega) (by omega)))
      sep_frame_apply entails_frame_left (Entails.of_eq (heap_merge off0 (r4 (off0 + g + 4 * cap)) (r4 (off0 + g + 4 * cap) + 16) (by omega) (by omega) (by omega)))
      sep_frame_apply entails_frame_left (Entails.of_eq (heap_merge off0 (r4 (off0 + g + 4 * cap) + 16) (r4 (r4 (off0 + g + 4 * cap) + 16)) (by omega) (by omega) (by omega)))
      sep_entail
    · rw [hsp', hsp5, hsp4, hsp3, hsp2, hsp1]; bv_omega
    · refine ⟨r19, r20, r21, r22, r23, r24, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hk'.1 25#5 (by simp), hk5.1 25#5 (by simp), hk4.1 25#5 (by simp), hk3.1 25#5 (by simp), hk2.1 25#5 (by simp), hk1.1 25#5 (by simp)]
      · rw [hk'.1 26#5 (by simp), hk5.1 26#5 (by simp), hk4.1 26#5 (by simp), hk3.1 26#5 (by simp), hk2.1 26#5 (by simp), hk1.1 26#5 (by simp)]
      · rw [hk'.1 27#5 (by simp), hk5.1 27#5 (by simp), hk4.1 27#5 (by simp), hk3.1 27#5 (by simp), hk2.1 27#5 (by simp), hk1.1 27#5 (by simp)]
      · rw [hk'.1 28#5 (by simp), hk5.1 28#5 (by simp), hk4.1 28#5 (by simp), hk3.1 28#5 (by simp), hk2.1 28#5 (by simp), hk1.1 28#5 (by simp)]
      · rw [hk'.2.1, hk5.2.1, hk4.2.1, hk3.2.1, hk2.2.1, hk1.2.1]
      · rw [hv', hk5.2.2, hk4.2.2, hk3.2.2, hk2.2.2, hk1.2.2]
  · simp only [hres, ↓reduceIte] at hpc4
    refine sepWP_of_pre_eq ?_ (tail3 s4 out ptr (newPtr off) w0 w1 w2 (digs msg) cap ((X >>> 12) % 16) ((X >>> 8) % 16) ((X >>> 4) % 16)
      (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 30#5)) a7 hdl (by omega) (by omega) (memRegion (newPtr off + 12#64) 4 ∗ ((s0.sp - 240#64 + 152#64) ↦₆₄ 4#64) ∗ ((s0.sp - 240#64 + 160#64) ↦₆₄ newPtr off) ∗ ((s0.sp - 240#64 + 168#64) ↦₆₄ 2#64) ∗ memRegion (0x230000#64 + BitVec.ofNat 64 off) (r4 off - off) ∗ HeapAt (r4 off + 16) ∗ ((s0.sp - 240#64 + 144#64) ↦₆₄ 32#64) ∗ stackFrameAt (s0.sp - 240#64) 112 ∗ memRegion (s0.sp - 240#64) 128 ∗ memRegion (0x230000#64 + BitVec.ofNat 64 off0) g ∗ (msgp ↦ₛ msg)) _ hpc4 hrun4 hal4 hx1 hx19 hx20' ?_)
    · simp only [Sv, hE, hdl, hsp4, hsp3, hsp2, hsp1, Nat.reduceMul]
      rw [show s0.sp - 240#64 + 240#64 - 64#64 = (s0.sp - 240#64 + 176#64) from by bv_omega]
      rw [show s0.sp - 240#64 + 240#64 - 56#64 = (s0.sp - 240#64 + 184#64) from by bv_omega]
      rw [show s0.sp - 240#64 + 240#64 - 48#64 = (s0.sp - 240#64 + 192#64) from by bv_omega]
      rw [show s0.sp - 240#64 + 240#64 - 40#64 = (s0.sp - 240#64 + 200#64) from by bv_omega]
      rw [show s0.sp - 240#64 + 240#64 - 32#64 = (s0.sp - 240#64 + 208#64) from by bv_omega]
      rw [show s0.sp - 240#64 + 240#64 - 24#64 = (s0.sp - 240#64 + 216#64) from by bv_omega]
      rw [show s0.sp - 240#64 + 240#64 - 16#64 = (s0.sp - 240#64 + 224#64) from by bv_omega]
      rw [show s0.sp - 240#64 + 240#64 - 8#64 = (s0.sp - 240#64 + 232#64) from by bv_omega]
      ac_rfl
    intro s' hpc' hrun' hsp' r19 r20 r21 r22 r23 r24 hk' hv'
    refine ⟨fun hmf => ?_, ?_, ?_⟩
    · simp only [Sv, hsp4, hsp3, hsp2, hsp1] at hmf
      rw [show s0.sp - 240#64 + 240#64 - 64#64 = (s0.sp - 240#64 + 176#64) from by bv_omega] at hmf
      rw [show s0.sp - 240#64 + 240#64 - 56#64 = (s0.sp - 240#64 + 184#64) from by bv_omega] at hmf
      rw [show s0.sp - 240#64 + 240#64 - 48#64 = (s0.sp - 240#64 + 192#64) from by bv_omega] at hmf
      rw [show s0.sp - 240#64 + 240#64 - 40#64 = (s0.sp - 240#64 + 200#64) from by bv_omega] at hmf
      rw [show s0.sp - 240#64 + 240#64 - 32#64 = (s0.sp - 240#64 + 208#64) from by bv_omega] at hmf
      rw [show s0.sp - 240#64 + 240#64 - 24#64 = (s0.sp - 240#64 + 216#64) from by bv_omega] at hmf
      rw [show s0.sp - 240#64 + 240#64 - 16#64 = (s0.sp - 240#64 + 224#64) from by bv_omega] at hmf
      rw [show s0.sp - 240#64 + 240#64 - 8#64 = (s0.sp - 240#64 + 232#64) from by bv_omega] at hmf
      simp only [wdig16Spec, hW]
      simp only [sepExists_sepConj_left, satisfies_sepExists]
      refine ⟨cap, off0 + g, r4 (off0 + g + 4 * cap) + 16, ?_⟩
      rw [sepConj_assoc, satisfies_pure_sepConj]
      subst hp ho
      refine ⟨⟨(by omega), (by omega), (by omega), (by omega)⟩, ?_⟩
      refine Satisfies.mono (sepConj_mono_left ?_) hmf
      simp only [newPtr]
      sep_frame_apply entails_frame_left (frame_close s0.sp (BitVec.ofNat 64 cap) (0x230000#64 + BitVec.ofNat 64 (off0 + g)) 32#64 4#64 (0x230000#64 + BitVec.ofNat 64 (r4 (off0 + g + 4 * cap))) 2#64 (s0.readReg64 (.gpr 30#5)) a7 (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)))
      sep_frame_apply entails_frame_left (cells16' (r4 (off0 + g + 4 * cap)) _ _ _ (by omega))
      sep_frame_apply entails_frame_left (Entails.of_eq (vec_tail (off0 + g) cap (by omega) (by omega)))
      sep_frame_apply entails_frame_left (Entails.of_eq (heap_merge (off0 + g + 140) (off0 + g + 4 * cap) (r4 (off0 + g + 4 * cap)) (by omega) (by omega) (by omega)))
      sep_frame_apply entails_frame_left (Entails.of_eq (heap_merge (off0 + g + 140) (r4 (off0 + g + 4 * cap)) (r4 (off0 + g + 4 * cap) + 16) (by omega) (by omega) (by omega)))
      sep_frame_apply entails_frame_left (Entails.of_eq (junk_at off0 g))
      sep_entail
    · rw [hsp', hsp4, hsp3, hsp2, hsp1]; bv_omega
    · refine ⟨r19, r20, r21, r22, r23, r24, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hk'.1 25#5 (by simp), hk4.1 25#5 (by simp), hk3.1 25#5 (by simp), hk2.1 25#5 (by simp), hk1.1 25#5 (by simp)]
      · rw [hk'.1 26#5 (by simp), hk4.1 26#5 (by simp), hk3.1 26#5 (by simp), hk2.1 26#5 (by simp), hk1.1 26#5 (by simp)]
      · rw [hk'.1 27#5 (by simp), hk4.1 27#5 (by simp), hk3.1 27#5 (by simp), hk2.1 27#5 (by simp), hk1.1 27#5 (by simp)]
      · rw [hk'.1 28#5 (by simp), hk4.1 28#5 (by simp), hk3.1 28#5 (by simp), hk2.1 28#5 (by simp), hk1.1 28#5 (by simp)]
      · rw [hk'.2.1, hk4.2.1, hk3.2.1, hk2.2.1, hk1.2.1]
      · rw [hv', hk4.2.2, hk3.2.2, hk2.2.2, hk1.2.2]

end Harness.Shake.WDig16
