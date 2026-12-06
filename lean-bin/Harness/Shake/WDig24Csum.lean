/-
`wots_digits::<24>`'s checksum block (`0x21e3cc` to the second `grow_one` call at `0x21e5c8`): the
48 digits summed with `add v.4s`/`addv`, the checksum `15·48 − Σ` shifted left by 4.
-/
import Harness.Shake.WDig24Loop
import Harness.Shake.WDig16Csum
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps
open Harness.Shake.WDig16 (pair128 pack64 fold_add add4_L4 addv_L4 L4 add4)

namespace Harness.Shake.WDig24

arm64_proof_prelude

/-- The 48 digit cells. -/
abbrev Digs (ptr : BitVec 64) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 : BitVec 32) : SepProp :=
  (ptr ↦₃₂ v0) ∗ ((ptr + 4#64) ↦₃₂ v1) ∗ ((ptr + 8#64) ↦₃₂ v2) ∗ ((ptr + 12#64) ↦₃₂ v3) ∗ ((ptr + 16#64) ↦₃₂ v4) ∗ ((ptr + 20#64) ↦₃₂ v5) ∗ ((ptr + 24#64) ↦₃₂ v6) ∗ ((ptr + 28#64) ↦₃₂ v7) ∗ ((ptr + 32#64) ↦₃₂ v8) ∗ ((ptr + 36#64) ↦₃₂ v9) ∗ ((ptr + 40#64) ↦₃₂ v10) ∗ ((ptr + 44#64) ↦₃₂ v11) ∗ ((ptr + 48#64) ↦₃₂ v12) ∗ ((ptr + 52#64) ↦₃₂ v13) ∗ ((ptr + 56#64) ↦₃₂ v14) ∗ ((ptr + 60#64) ↦₃₂ v15) ∗ ((ptr + 64#64) ↦₃₂ v16) ∗ ((ptr + 68#64) ↦₃₂ v17) ∗ ((ptr + 72#64) ↦₃₂ v18) ∗ ((ptr + 76#64) ↦₃₂ v19) ∗ ((ptr + 80#64) ↦₃₂ v20) ∗ ((ptr + 84#64) ↦₃₂ v21) ∗ ((ptr + 88#64) ↦₃₂ v22) ∗ ((ptr + 92#64) ↦₃₂ v23) ∗ ((ptr + 96#64) ↦₃₂ v24) ∗ ((ptr + 100#64) ↦₃₂ v25) ∗ ((ptr + 104#64) ↦₃₂ v26) ∗ ((ptr + 108#64) ↦₃₂ v27) ∗ ((ptr + 112#64) ↦₃₂ v28) ∗ ((ptr + 116#64) ↦₃₂ v29) ∗ ((ptr + 120#64) ↦₃₂ v30) ∗ ((ptr + 124#64) ↦₃₂ v31) ∗ ((ptr + 128#64) ↦₃₂ v32) ∗ ((ptr + 132#64) ↦₃₂ v33) ∗ ((ptr + 136#64) ↦₃₂ v34) ∗ ((ptr + 140#64) ↦₃₂ v35) ∗ ((ptr + 144#64) ↦₃₂ v36) ∗ ((ptr + 148#64) ↦₃₂ v37) ∗ ((ptr + 152#64) ↦₃₂ v38) ∗ ((ptr + 156#64) ↦₃₂ v39) ∗ ((ptr + 160#64) ↦₃₂ v40) ∗ ((ptr + 164#64) ↦₃₂ v41) ∗ ((ptr + 168#64) ↦₃₂ v42) ∗ ((ptr + 172#64) ↦₃₂ v43) ∗ ((ptr + 176#64) ↦₃₂ v44) ∗ ((ptr + 180#64) ↦₃₂ v45) ∗ ((ptr + 184#64) ↦₃₂ v46) ∗ ((ptr + 188#64) ↦₃₂ v47)

/-- The checksum word `11520 − (Σ digits << 4)`. -/
abbrev cs (vs : BitVec 32) : BitVec 32 := 11520#32 - vs <<< 4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem block (s : State) (ptr u0 u1 u2 : BitVec 64) (cap : Nat) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 : BitVec 32) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e3cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x21e5c8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 0#5) = s.sp + 216#64 →
      s'.readReg64 (.gpr 20#5) = BitVec.setWidth 64 (cs (v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7 + v8 + v9 + v10 + v11 + v12 + v13 + v14 + v15 + v16 + v17 + v18 + v19 + v20 + v21 + v22 + v23 + v24 + v25 + v26 + v27 + v28 + v29 + v30 + v31 + v32 + v33 + v34 + v35 + v36 + v37 + v38 + v39 + v40 + v41 + v42 + v43 + v44 + v45 + v46 + v47)) →
      s'.readReg64 (.gpr 21#5) =
        BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (cs (v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7 + v8 + v9 + v10 + v11 + v12 + v13 + v14 + v15 + v16 + v17 + v18 + v19 + v20 + v21 + v22 + v23 + v24 + v25 + v26 + v27 + v28 + v29 + v30 + v31 + v32 + v33 + v34 + v35 + v36 + v37 + v38 + v39 + v40 + v41 + v42 + v43 + v44 + v45 + v46 + v47)) >>> 12 &&& 15#64)) →
      KeepRegs [19#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (Digs ptr v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 ∗ memRegion s.sp 192 ∗ ((s.sp + 192#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
          ((s.sp + 200#64) ↦₆₄ ptr) ∗ ((s.sp + 208#64) ↦₆₄ 48#64) ∗ ((s.sp + 216#64) ↦₆₄ 0#64) ∗
          ((s.sp + 224#64) ↦₆₄ 4#64) ∗ ((s.sp + 232#64) ↦₆₄ 0#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Digs ptr v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 ∗ (s.sp ↦₆₄ z0) ∗ ((s.sp + 8#64) ↦₆₄ z1) ∗ ((s.sp + 16#64) ↦₆₄ z2) ∗ ((s.sp + 24#64) ↦₆₄ z3) ∗ ((s.sp + 32#64) ↦₆₄ z4) ∗ ((s.sp + 40#64) ↦₆₄ z5) ∗ ((s.sp + 48#64) ↦₆₄ z6) ∗ ((s.sp + 56#64) ↦₆₄ z7) ∗ ((s.sp + 64#64) ↦₆₄ z8) ∗ ((s.sp + 72#64) ↦₆₄ z9) ∗ ((s.sp + 80#64) ↦₆₄ z10) ∗ ((s.sp + 88#64) ↦₆₄ z11) ∗ ((s.sp + 96#64) ↦₆₄ z12) ∗ ((s.sp + 104#64) ↦₆₄ z13) ∗ ((s.sp + 112#64) ↦₆₄ z14) ∗ ((s.sp + 120#64) ↦₆₄ z15) ∗ ((s.sp + 128#64) ↦₆₄ z16) ∗ ((s.sp + 136#64) ↦₆₄ z17) ∗ ((s.sp + 144#64) ↦₆₄ z18) ∗ ((s.sp + 152#64) ↦₆₄ z19) ∗ ((s.sp + 160#64) ↦₆₄ z20) ∗ ((s.sp + 168#64) ↦₆₄ z21) ∗ ((s.sp + 176#64) ↦₆₄ z22) ∗ ((s.sp + 184#64) ↦₆₄ z23) ∗ ((s.sp + 192#64) ↦₆₄ u0) ∗ ((s.sp + 200#64) ↦₆₄ u1) ∗
        ((s.sp + 208#64) ↦₆₄ u2) ∗ ((s.sp + 216#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
        ((s.sp + 224#64) ↦₆₄ ptr) ∗ ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 48) ∗ F) post := by
  have hcode := wdig24_hasCode
  simp only [Digs]
  wp_sym_steps 58
  rw [pair128 s.sp (s.sp + 8#64) _ _ _ (by bv_omega), pair128 (s.sp + 16#64) (s.sp + 24#64) _ _ _ (by bv_omega)]
  wp_sym_step
  wp_sym_steps 16
  rw [pair128 (s.sp + 112#64) (s.sp + 120#64) _ _ _ (by bv_omega), pair128 (s.sp + 128#64) (s.sp + 136#64) _ _ _ (by bv_omega)]
  wp_sym_step
  wp_sym_steps 2
  wp_sym_step
  rw [fold_add]
  wp_sym_steps 6
  rw [pair128 (s.sp + 176#64) (s.sp + 184#64) _ _ _ (by bv_omega)]
  wp_sym_step
  wp_sym_steps 15
  rw [pair128 (s.sp + 144#64) (s.sp + 152#64) _ _ _ (by bv_omega), pair128 (s.sp + 160#64) (s.sp + 168#64) _ _ _ (by bv_omega)]
  wp_sym_step
  wp_sym_steps 2
  wp_sym_step
  rw [fold_add]
  wp_sym_steps 1
  rw [pair128 (s.sp + 80#64) (s.sp + 88#64) _ _ _ (by bv_omega), pair128 (s.sp + 96#64) (s.sp + 104#64) _ _ _ (by bv_omega)]
  wp_sym_step
  wp_sym_steps 2
  wp_sym_step
  rw [fold_add]
  wp_sym_steps 1
  rw [pair128 (s.sp + 32#64) (s.sp + 40#64) _ _ _ (by bv_omega)]
  wp_sym_step
  wp_sym_step
  rw [fold_add]
  wp_sym_step
  rw [fold_add]
  rw [pair128 (s.sp + 48#64) (s.sp + 56#64) _ _ _ (by bv_omega), pair128 (s.sp + 64#64) (s.sp + 72#64) _ _ _ (by bv_omega)]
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
  rw [fold_add]
  wp_sym_step
  rw [fold_add]
  wp_sym_step
  wp_sym_step
  wp_sym_steps 4
  refine SepWP.weaken_pre ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) (by simp [wp_norm])
    ?_ ?_ ?_)
  · simp only [Digs]
    sep_entail
  · simp only [wp_norm]
    simp only [WDig16.pack64]
    repeat rw [add4_L4]
    rw [addv_L4]
    simp only [cs]; ac_rfl
  · simp only [wp_norm]
    simp only [WDig16.pack64]
    repeat rw [add4_L4]
    rw [addv_L4]
    simp only [cs]; ac_rfl
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.WDig24
