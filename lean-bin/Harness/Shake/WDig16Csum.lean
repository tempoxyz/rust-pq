/-
`wots_digits::<16>`'s checksum block (`0x2196b0` to the second `grow_one` call at `0x219810`): the 32
digits summed with `add v.4s`/`addv`, the checksum `15·32 − Σ` shifted left by 4.
-/
import Harness.Shake.WDig16Lanes
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps

namespace Harness.Shake.WDig16

arm64_proof_prelude

theorem pair128 (a b x y : BitVec 64) (R : SepProp) (hab : a + 8#64 = b) :
    ((a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ R) = ((a ↦₁₂₈ (y ++ x)) ∗ R) := by
  have h0 : (y ++ x).extractLsb' 0 64 = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have h1 : (y ++ x).extractLsb' 64 64 = y := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  subst hab; rw [pointsTo128_split64, sepConj_assoc, h0, h1]

theorem pack64 (x y : BitVec 32) :
    (BitVec.zeroExtend 64 x ||| BitVec.zeroExtend 64 y <<< 32) = y ++ x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
    BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, show i - 32 < 64 by omega, BitVec.getLsbD_of_ge x i (by omega)]

/-- The 32 digit cells. -/
abbrev Digs (ptr : BitVec 64) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 32) : SepProp :=
  (ptr ↦₃₂ v0) ∗ ((ptr + 4#64) ↦₃₂ v1) ∗ ((ptr + 8#64) ↦₃₂ v2) ∗ ((ptr + 12#64) ↦₃₂ v3) ∗ ((ptr + 16#64) ↦₃₂ v4) ∗ ((ptr + 20#64) ↦₃₂ v5) ∗ ((ptr + 24#64) ↦₃₂ v6) ∗ ((ptr + 28#64) ↦₃₂ v7) ∗ ((ptr + 32#64) ↦₃₂ v8) ∗ ((ptr + 36#64) ↦₃₂ v9) ∗ ((ptr + 40#64) ↦₃₂ v10) ∗ ((ptr + 44#64) ↦₃₂ v11) ∗ ((ptr + 48#64) ↦₃₂ v12) ∗ ((ptr + 52#64) ↦₃₂ v13) ∗ ((ptr + 56#64) ↦₃₂ v14) ∗ ((ptr + 60#64) ↦₃₂ v15) ∗ ((ptr + 64#64) ↦₃₂ v16) ∗ ((ptr + 68#64) ↦₃₂ v17) ∗ ((ptr + 72#64) ↦₃₂ v18) ∗ ((ptr + 76#64) ↦₃₂ v19) ∗ ((ptr + 80#64) ↦₃₂ v20) ∗ ((ptr + 84#64) ↦₃₂ v21) ∗ ((ptr + 88#64) ↦₃₂ v22) ∗ ((ptr + 92#64) ↦₃₂ v23) ∗ ((ptr + 96#64) ↦₃₂ v24) ∗ ((ptr + 100#64) ↦₃₂ v25) ∗ ((ptr + 104#64) ↦₃₂ v26) ∗ ((ptr + 108#64) ↦₃₂ v27) ∗ ((ptr + 112#64) ↦₃₂ v28) ∗ ((ptr + 116#64) ↦₃₂ v29) ∗ ((ptr + 120#64) ↦₃₂ v30) ∗ ((ptr + 124#64) ↦₃₂ v31)

/-- The checksum word `7680 − (Σ digits << 4)`. -/
abbrev cs (vs : BitVec 32) : BitVec 32 := 7680#32 - vs <<< 4

set_option maxHeartbeats 64000000 in
theorem block (s : State) (ptr u0 u1 u2 : BitVec 64) (cap : Nat) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : BitVec 32) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2196b0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x219810#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 0#5) = s.sp + 152#64 →
      s'.readReg64 (.gpr 20#5) = BitVec.setWidth 64 (cs (v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7 + v8 + v9 + v10 + v11 + v12 + v13 + v14 + v15 + v16 + v17 + v18 + v19 + v20 + v21 + v22 + v23 + v24 + v25 + v26 + v27 + v28 + v29 + v30 + v31)) →
      s'.readReg64 (.gpr 21#5) =
        BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (cs (v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7 + v8 + v9 + v10 + v11 + v12 + v13 + v14 + v15 + v16 + v17 + v18 + v19 + v20 + v21 + v22 + v23 + v24 + v25 + v26 + v27 + v28 + v29 + v30 + v31)) >>> 12 &&& 15#64)) →
      KeepRegs [19#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (Digs ptr v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 ∗ memRegion s.sp 128 ∗ ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
          ((s.sp + 136#64) ↦₆₄ ptr) ∗ ((s.sp + 144#64) ↦₆₄ 32#64) ∗ ((s.sp + 152#64) ↦₆₄ 0#64) ∗
          ((s.sp + 160#64) ↦₆₄ 4#64) ∗ ((s.sp + 168#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Digs ptr v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 ∗ (s.sp ↦₆₄ z0) ∗ ((s.sp + 8#64) ↦₆₄ z1) ∗ ((s.sp + 16#64) ↦₆₄ z2) ∗ ((s.sp + 24#64) ↦₆₄ z3) ∗ ((s.sp + 32#64) ↦₆₄ z4) ∗ ((s.sp + 40#64) ↦₆₄ z5) ∗ ((s.sp + 48#64) ↦₆₄ z6) ∗ ((s.sp + 56#64) ↦₆₄ z7) ∗ ((s.sp + 64#64) ↦₆₄ z8) ∗ ((s.sp + 72#64) ↦₆₄ z9) ∗ ((s.sp + 80#64) ↦₆₄ z10) ∗ ((s.sp + 88#64) ↦₆₄ z11) ∗ ((s.sp + 96#64) ↦₆₄ z12) ∗ ((s.sp + 104#64) ↦₆₄ z13) ∗ ((s.sp + 112#64) ↦₆₄ z14) ∗ ((s.sp + 120#64) ↦₆₄ z15) ∗ ((s.sp + 128#64) ↦₆₄ u0) ∗ ((s.sp + 136#64) ↦₆₄ u1) ∗
        ((s.sp + 144#64) ↦₆₄ u2) ∗ ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
        ((s.sp + 160#64) ↦₆₄ ptr) ∗ ((s.sp + 168#64) ↦₆₄ BitVec.ofNat 64 32) ∗ F) post := by
  have hcode := wdig16_hasCode
  simp only [Digs]
  wp_sym_steps 9
  wp_sym_steps 25
  rw [pair128 s.sp (s.sp + 8#64) _ _ _ (by bv_omega), pair128 (s.sp + 16#64) (s.sp + 24#64) _ _ _ (by bv_omega)]
  wp_sym_step
  wp_sym_steps 8
  rw [pair128 (s.sp + 96#64) (s.sp + 104#64) _ _ _ (by bv_omega), pair128 (s.sp + 112#64) (s.sp + 120#64) _ _ _ (by bv_omega)]
  wp_sym_step
  wp_sym_steps 2
  wp_sym_step
  rw [fold_add]
  wp_sym_step
  rw [fold_add]
  wp_sym_step
  wp_sym_step
  rw [fold_add]
  wp_sym_steps 20
  rw [pair128 (s.sp + 32#64) (s.sp + 40#64) _ _ _ (by bv_omega), pair128 (s.sp + 48#64) (s.sp + 56#64) _ _ _ (by bv_omega)]
  wp_sym_step
  wp_sym_steps 6
  rw [pair128 (s.sp + 64#64) (s.sp + 72#64) _ _ _ (by bv_omega), pair128 (s.sp + 80#64) (s.sp + 88#64) _ _ _ (by bv_omega)]
  wp_sym_step
  wp_sym_step
  rw [fold_add]
  wp_sym_step
  rw [fold_add]
  wp_sym_step
  rw [fold_add]
  wp_sym_step
  rw [fold_add]
  wp_sym_step
  wp_sym_step
  wp_sym_step
  wp_sym_steps 3
  refine SepWP.weaken_pre ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) (by simp [wp_norm])
    ?_ ?_ ?_)
  · simp only [Digs]
    sep_entail
  · simp only [wp_norm]
    repeat rw [pack64]
    repeat rw [add4_L4]
    rw [addv_L4]
    simp only [cs]; ac_rfl
  · simp only [wp_norm]
    repeat rw [pack64]
    repeat rw [add4_L4]
    rw [addv_L4]
    simp only [cs]; ac_rfl
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.WDig16
