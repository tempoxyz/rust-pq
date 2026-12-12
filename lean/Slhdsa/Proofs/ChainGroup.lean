import Slhdsa.Proofs.Hash
open Aeneas Aeneas.Std Result

/-! Independent SHA-256 chains in one batch. Column j starts at its own
counter and runs the specified number of steps. -/

namespace slhdsa
namespace ChainLanes

open Sha256Lanes

abbrev Group := Blocks 8#usize
abbrev Digests := Array (Array U32 8#usize) 8#usize

theorem get_slice {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (hi : i.val < s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i =
      ok (some s.val[i.val]!) := by
  obtain ⟨_, eq, rfl⟩ := spec_imp_exists (slice_get_usize_spec s i hi)
  rw [eq, getElem!_eq _ _ hi]

private def counter (b : Array U8 64#usize) (t : Nat) :=
  (bytes b.val).take 18 ++ Spec.toByte t 4 ++ (bytes b.val).drop 22

private def value (b : Array U8 64#usize) (n : Nat) (digest : Array U32 8#usize) :=
  (bytes b.val).take 22 ++ (ser (wv digest.val)).take n ++ (bytes b.val).drop (22 + n)

private theorem counters_spec (group : Group) (start : Array U32 8#usize) (step : U32)
    (bound : ∀ j < 8, (start.val[j]!).val + step.val ≤ U32.max) :
    hash.lanes.counters group start step ⦃ out =>
      ∀ j < 8, bytes (out.val[j]!).val =
        counter (group.val[j]!) ((start.val[j]!).val + step.val) ⦄ := by
  unfold hash.lanes.counters hash.lanes.counters_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Group × Usize) => 8 - p.2.val)
    (inv := fun p => ∀ j < 8, bytes (p.1.val[j]!).val =
      if j < p.2.val then counter (group.val[j]!) ((start.val[j]!).val + step.val)
      else bytes (group.val[j]!).val)
  · rintro ⟨blocks, lane⟩ inv
    simp only at inv
    simp only [hash.lanes.counters_loop.body]
    split
    · have hl : lane.val < 8 := by scalar_tac
      have bnd := bound _ hl
      simp only [step_simps, get_array start lane hl, lift, bind_ok, get_array_mut blocks lane hl,
        Array.to_slice_mut, core.option.Option.expect, Result.ofOption,
        core_option_expect_mut_some, array_from_slice_set_opt]
      step as ⟨t, ht⟩
      step as ⟨o, back, win, restore⟩
      simp only [win, core_option_expect_mut_some, bind_ok]
      step as ⟨copy, hc⟩
      step as ⟨lane1, inc⟩
      refine ⟨?_, by omega⟩
      intro j hj
      rw [get_set _ _ _ hl, inc]
      by_cases eq : j = lane.val
      · subst j
        have orig : bytes (blocks.val[lane.val]!).val = bytes (group.val[lane.val]!).val := by
          simpa using inv lane.val hl
        simp only [ite_true, Nat.lt_succ_self, hc, restore (core.num.U32.to_be_bytes t).to_slice (by simp [Slice.length])]
        rw [Array.from_slice_val _ _ (by simp), Slice.from_val, Array.val_to_slice,
          Array.val_to_slice, bytes_setSlice _ _ _ (by simp), u32_to_be_bytes_bytes, orig, ht]
        simp [counter]
      · simp only [eq, ite_false, show j < lane.val + 1 ↔ j < lane.val by omega]
        exact inv j hj
    · simp only [WP.spec_ok]
      intro j hj
      simpa only [show j < lane.val by scalar_tac, ite_true] using inv j hj
  · simp

private theorem store_spec (N : Usize) (hN : N.val ≤ 32)
    (group : Group) (digests : Digests) :
    hash.lanes.store N group digests ⦃ out =>
      ∀ j < 8, bytes (out.val[j]!).val = value (group.val[j]!) N.val (digests.val[j]!) ⦄ := by
  unfold hash.lanes.store hash.lanes.store_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Group × Usize) => 8 - p.2.val)
    (inv := fun p => ∀ j < 8, bytes (p.1.val[j]!).val =
      if j < p.2.val then value (group.val[j]!) N.val (digests.val[j]!)
      else bytes (group.val[j]!).val)
  · rintro ⟨blocks, lane⟩ inv
    simp only at inv
    simp only [hash.lanes.store_loop.body]
    split
    · have hl : lane.val < 8 := by scalar_tac
      simp only [step_simps, get_array digests lane hl, lift, bind_ok, get_array_mut blocks lane hl,
        Array.to_slice_mut, core.option.Option.expect, Result.ofOption,
        core_option_expect_mut_some, array_from_slice_set_opt]
      step as ⟨stop, hstop⟩
      step as ⟨o, back, win, restore⟩
      simp only [win, core_option_expect_mut_some, bind_ok]
      let* ⟨digest, hd⟩ ← trunc_spec N hN (digests.val[lane.val]!)
      have fit : stop.val ≤ 64 := by omega
      step as ⟨copy, hc⟩
      · simp [Slice.length, List.slice, hstop]; omega
      step as ⟨lane1, inc⟩
      refine ⟨?_, by omega⟩
      intro j hj
      rw [get_set _ _ _ hl, inc]
      by_cases eq : j = lane.val
      · subst j
        have orig : bytes (blocks.val[lane.val]!).val = bytes (group.val[lane.val]!).val := by
          simpa using inv lane.val hl
        simp only [ite_true, Nat.lt_succ_self, hc, restore digest.to_slice (by simp [Slice.length, hstop])]
        rw [Array.from_slice_val _ _ (by simp), Slice.from_val, Array.val_to_slice,
          Array.val_to_slice, bytes_setSlice _ _ _ (by simp; omega), hd, orig]
        simp [value]
      · simp only [eq, ite_false, show j < lane.val + 1 ↔ j < lane.val by omega]
        exact inv j hj
    · simp only [WP.spec_ok]
      intro j hj
      simpa only [show j < lane.val by scalar_tac, ite_true] using inv j hj
  · simp

theorem run_spec (N : Usize) (hN : N.val ≤ 32) (state : Array U32 8#usize)
    (group : Group) (start : Array U32 8#usize) (steps : U32)
    (bound : ∀ j < 8, (start.val[j]!).val + steps.val ≤ U32.max) :
    hash.lanes.run N state group start steps ⦃ r => ∀ j < 8, bytes (r.val[j]!).val =
      runBlock N.val (wv state.val) (bytes (group.val[j]!).val)
        (start.val[j]!).val ((start.val[j]!).val + steps.val) ⦄ := by
  unfold hash.lanes.run hash.lanes.run_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Group × U32) => steps.val - p.2.val)
    (inv := fun p => p.2.val ≤ steps.val ∧ ∀ j < 8, bytes (p.1.val[j]!).val =
      runBlock N.val (wv state.val) (bytes (group.val[j]!).val)
        (start.val[j]!).val ((start.val[j]!).val + p.2.val))
  · rintro ⟨blocks, t⟩ ⟨le, inv⟩
    simp only at le inv
    simp only [hash.lanes.run_loop.body]
    split
    · have lt : t.val < steps.val := by scalar_tac
      let* ⟨input, hin⟩ ← counters_spec blocks start t (by
        intro j hj
        have := bound j hj
        omega)
      let* ⟨digests, hd⟩ ← compress_lanes_spec state input
      let* ⟨out, hout⟩ ← store_spec N hN input digests
      step as ⟨next, inc⟩
      refine ⟨by omega, ?_, by omega⟩
      intro j hj
      rw [hout j hj, inc, runBlock_succ, ← inv j hj]
      unfold value stepBlock
      rw [hd j hj, hin j hj]
      rfl
    · simp only [WP.spec_ok]
      have eq : t.val = steps.val := by scalar_tac
      rwa [← eq]
  · simp [runBlock]

abbrev BlockSlice := Slice (Array U8 64#usize)

def prefixDone (N : Usize) (state : Array U32 8#usize)
    (orig : BlockSlice) (start stop : Slice U32) (blocks : BlockSlice) (i : Usize) : Prop :=
  i.val ≤ orig.length ∧ blocks.length = orig.length ∧
    (∀ j < i.val, bytes (blocks.val[j]!).val =
      runBlock N.val (wv state.val) (bytes (orig.val[j]!).val)
        (start.val[j]!).val (stop.val[j]!).val) ∧
    (∀ j, i.val ≤ j → blocks.val[j]! = orig.val[j]!)

end slhdsa.ChainLanes
