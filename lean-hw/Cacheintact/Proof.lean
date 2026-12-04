import Cacheintact.Funs

/-! The on-hit comparison of a cached layer `d - 2` tree. A hit is returned
only when the stored root cell equals the copy taken at build time. -/

open Aeneas Aeneas.Std Result
namespace slhdsa.cache

private theorem bytes_allM (xs ys : List U8) (same : xs.length = ys.length) :
    List.allM (fun (p : U8 × U8) => (ok (decide (p.1.val = p.2.val)) : Result Bool)) (xs.zip ys) =
      ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at same
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at same
      simp only [List.zip_cons_cons, List.allM]
      by_cases hxy : x = y
      · subst hxy
        simp [ih ys same]
      · have : ¬ x.val = y.val := fun hv => hxy (by scalar_tac)
        simp [hxy, this]
        rfl

theorem array_eq {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b ⦃ r => r = decide (a = b) ⦄ := by
  unfold core.array.equality.PartialEqArray.eq
  simp
  rw [bytes_allM _ _ (by simp)]
  simp
  simp [Array.eq_iff]

/-- The exact behaviour of the check: the entry's nodes are returned when
the stored root equals its copy, and nothing is returned otherwise. -/
theorem intact {N : Usize} (entry : LayerD2Entry N) (positive : 0 < entry.nodes.length) :
    intact_nodes entry ⦃ r =>
      r = if entry.nodes.val[entry.nodes.length-1]! = entry.root
        then some (alloc.vec.Vec.deref entry.nodes) else none ⦄ := by
  unfold intact_nodes tree_root
  simp only [alloc.vec.Vec.deref]
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  step with array_eq as ⟨b, hb⟩
  have cell : a = entry.nodes.val[entry.nodes.length-1]! := by
    simp_all [getElem!_pos]
  by_cases same : entry.nodes.val[entry.nodes.length-1]! = entry.root
  · simp_all
  · simp_all

/-- Stored-value fault statement. If the build-time copy is undamaged, any
tree the check lets through has the build-time root in its root cell,
whatever happened to the stored nodes. -/
theorem intact_hit_root {N : Usize} (entry : LayerD2Entry N) (positive : 0 < entry.nodes.length)
    (built : Array U8 N) (copy : entry.root = built) :
    intact_nodes entry ⦃ r => ∀ tree, r = some tree →
      tree.val[tree.length-1]! = built ∧ tree = alloc.vec.Vec.deref entry.nodes ⦄ := by
  apply WP.spec_mono (intact entry positive)
  intro r result tree hit
  subst copy
  by_cases same : entry.nodes.val[entry.nodes.length-1]! = entry.root
  · simp only [same, ite_true] at result
    rw [result] at hit
    cases hit
    exact ⟨by simpa [alloc.vec.Vec.deref] using same, rfl⟩
  · simp only [same, ite_false] at result
    rw [result] at hit
    cases hit

/-- The other single fault. If the stored root cell is undamaged, the check
never substitutes a different value for it: a damaged copy only turns the
hit into a miss. -/
theorem intact_miss_or_same {N : Usize} (entry : LayerD2Entry N)
    (positive : 0 < entry.nodes.length) :
    intact_nodes entry ⦃ r => r = none ∨ r = some (alloc.vec.Vec.deref entry.nodes) ⦄ := by
  apply WP.spec_mono (intact entry positive)
  intro r result
  split at result <;> simp [result]

end slhdsa.cache
