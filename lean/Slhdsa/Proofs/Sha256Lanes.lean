import Slhdsa.Proofs.SafeOps
open Aeneas Aeneas.Std Result

/-! The portable SHA-256 working state is a matrix, one word per row.
Reading a column and writing a new column back neither mixes lanes nor
changes the order of the words. These facts do not depend on the width. -/

namespace slhdsa.Sha256Lanes

variable {L rows : Usize}

abbrev Matrix (rows L : Usize) := Array (Array U32 L) rows
abbrev Work (L : Usize) := Matrix 8#usize L
abbrev Words (L : Usize) := Matrix 64#usize L
abbrev Blocks (L : Usize) := Array (Array U8 64#usize) L

def cell (v : Matrix rows L) (i lane : Nat) : U32 := (v.val[i]!).val[lane]!

theorem get_array {α : Type} [Inhabited α] (a : Array α L) (i : Usize)
    (hi : i.val < L.val) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) a.to_slice i =
      ok (some (a.val[i.val]!)) := by
  obtain ⟨_, eq, rfl⟩ := spec_imp_exists (slice_get_usize_spec a.to_slice i (by scalar_tac))
  rw [eq, getElem!_eq _ _ (by scalar_tac)]
  simp only [Array.val_to_slice]

theorem get_array_mut {α : Type} [Inhabited α] (a : Array α L) (i : Usize)
    (hi : i.val < L.val) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) a.to_slice i =
      ok (some (a.val[i.val]!), a.to_slice.set_opt i) := by
  rw [array_get_mut_usize a i hi, getElem!_eq _ _ (by scalar_tac)]

theorem get_set {α : Type} [Inhabited α] (a : Array α L) (i : Usize) (x : α)
    (hi : i.val < L.val) (j : Nat) :
    (a.set i x).val[j]! = if j = i.val then x else a.val[j]! := by
  rw [Array.set_val_eq]
  by_cases eq : j = i.val
  · subst j; simp [hi]
  · simp [List.getElem!_eq_getElem?_getD, eq]

theorem cell_set (v : Matrix rows L) (i lane : Usize) (x : U32)
    (hi : i.val < rows.val) (hl : lane.val < L.val) (j k : Nat) :
    cell (v.set i ((v.val[i.val]!).set lane x)) j k =
      if j = i.val ∧ k = lane.val then x else cell v j k := by
  unfold cell
  rw [get_set _ _ _ hi]
  by_cases eq : j = i.val
  · simp only [eq, ite_true, true_and, get_set _ _ _ hl]
  · simp only [eq, ite_false, false_and]

theorem read_spec (v : Work L) (lane : Usize) (hl : lane.val < L.val) :
    sha256.lanes.read v lane ⦃ out =>
      ∀ j < 8, out.val[j]! = cell v j lane.val ⦄ := by
  unfold sha256.lanes.read sha256.lanes.read_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Array U32 8#usize × Usize) => 8 - p.2.val)
    (inv := fun p => ∀ j < p.2.val, p.1.val[j]! = cell v j lane.val)
  · rintro ⟨out, i⟩ inv
    simp only at inv
    simp only [sha256.lanes.read_loop.body]
    split
    · have hi : i.val < 8 := by scalar_tac
      simp only [step_simps, lift, bind_ok, Array.to_slice_mut, get_array v i hi, get_array _ lane hl,
        get_array_mut out i hi, core.option.Option.expect, Result.ofOption,
        core_option_expect_mut_some, array_from_slice_set_opt]
      step as ⟨next, inc⟩
      refine ⟨?_, by omega⟩
      intro j hj
      rw [get_set _ _ _ hi]
      split
      · subst j; rfl
      · exact inv j (by omega)
    · simp only [WP.spec_ok]
      exact fun j hj => inv j (by scalar_tac)
  · simp

theorem write_spec (v : Work L) (lane : Usize) (next : Array U32 8#usize)
    (hl : lane.val < L.val) :
    sha256.lanes.step_loop v lane next 0#usize ⦃ out =>
      ∀ j < 8, ∀ k, cell out j k =
        if k = lane.val then next.val[j]! else cell v j k ⦄ := by
  unfold sha256.lanes.step_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Work L × Usize) => 8 - p.2.val)
    (inv := fun p => ∀ j < 8, ∀ k, cell p.1 j k =
      if j < p.2.val ∧ k = lane.val then next.val[j]! else cell v j k)
  · rintro ⟨work, i⟩ inv
    simp only at inv
    simp only [sha256.lanes.step_loop.body]
    split
    · have hi : i.val < 8 := by scalar_tac
      simp only [step_simps, lift, bind_ok, Array.to_slice_mut, get_array next i hi, get_array_mut work i hi,
        get_array_mut _ lane hl, core.option.Option.expect, Result.ofOption,
        core_option_expect_mut_some, array_from_slice_set_opt]
      step as ⟨i1, inc⟩
      refine ⟨?_, by omega⟩
      intro j hj k
      rw [cell_set _ _ _ _ hi hl, inv j hj k, inc]
      by_cases eq : j = i.val
      · simp [eq]
      · simp only [eq, false_and, ite_false, show j < i.val + 1 ↔ j < i.val by omega]
    · simp only [WP.spec_ok]
      intro j hj k
      simpa only [show j < i.val by scalar_tac, true_and] using inv j hj k
  · simp

end slhdsa.Sha256Lanes
