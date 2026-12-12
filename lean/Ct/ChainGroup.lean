import Ct.Hash

/-! The portable batch decision depends only on the lengths and public
step ranges. The counter and value writes leave each block's head intact. -/

open Aeneas Aeneas.Std Ct

namespace Ct.Hash
open slhdsa_leak Ct.Util

abbrev Group := Array Block 8#usize
private abbrev Digests := Array (Array U32 8#usize) 8#usize

/-- The two successful mutable borrows pick blocks with the same public head. -/
private theorem borrowed {a a' : Group} {i : Usize} {o o' : Option Block}
    {b b' : Block} {msg : Str} {back back' : Option Block → Slice Block}
    {eb eb' : Block → Option Block}
    (h : HeadsEq a.val a'.val)
    (hp : Std.core.slice.Slice.get_mut (Std.core.slice.index.SliceIndexUsizeSlice Block)
      a.to_slice i = .ok (o, back))
    (hp' : Std.core.slice.Slice.get_mut (Std.core.slice.index.SliceIndexUsizeSlice Block)
      a'.to_slice i = .ok (o', back'))
    (he : Std.core.option.Option.expect_mut o msg = .ok (b, eb))
    (he' : Std.core.option.Option.expect_mut o' msg = .ok (b', eb')) : HeadEq b b' := by
  obtain ⟨ho, _⟩ := Ct.Facts.option_expect_mut_ok he
  obtain ⟨ho', _⟩ := Ct.Facts.option_expect_mut_ok he'
  obtain ⟨eq, ok⟩ := (Heads.slice_get_mut_usize_ok hp).1 b ho
  obtain ⟨eq', _⟩ := (Heads.slice_get_mut_usize_ok hp').1 b' ho'
  rw [eq, eq', Array.val_to_slice, Array.val_to_slice]
  exact Heads.getElem! h i.val (by simpa [Slice.length] using ok)

@[ct_rel] theorem lanes_counters (group group' : Group) (start : Array U32 8#usize)
    (step : U32) (h : HeadsEq group.val group'.val) :
    Rel (hash.lanes.counters group start step) (hash.lanes.counters group' start step)
      (fun p q => HeadsEq p.val q.val) := by
  unfold hash.lanes.counters hash.lanes.counters_loop
  refine Rel.loop (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) ?_ ⟨h, rfl⟩
  rintro ⟨a, i⟩ ⟨a', i'⟩ ⟨ha, (rfl : i = i')⟩
  unfold hash.lanes.counters_loop.body
  ct_steps_h
  all_goals try (ct_facts; ct_facts_get; simp_all; done)
  simp only [CFRel_cont_cont, and_true]
  have hb := borrowed ha ‹_› ‹_› ‹_› ‹_›
  apply (Heads.get_mut_expect_back ha ‹_› ‹_› ‹_› ‹_›).1
  peel_head

@[ct_rel] theorem lanes_store (N : Usize) (group group' : Group)
    (digests digests' : Digests) (h : HeadsEq group.val group'.val) :
    Rel (hash.lanes.store N group digests) (hash.lanes.store N group' digests')
      (fun p q => HeadsEq p.val q.val) := by
  unfold hash.lanes.store hash.lanes.store_loop
  refine Rel.loop (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) ?_ ⟨h, rfl⟩
  rintro ⟨a, i⟩ ⟨a', i'⟩ ⟨ha, (rfl : i = i')⟩
  unfold hash.lanes.store_loop.body
  ct_steps_h
  all_goals try (ct_facts; ct_facts_get; simp_all; done)
  simp only [CFRel_cont_cont, and_true]
  have hb := borrowed ha ‹_› ‹_› ‹_› ‹_›
  apply (Heads.get_mut_expect_back ha ‹_› ‹_› ‹_› ‹_›).1
  peel_head

@[ct_rel] theorem lanes_run (N : Usize) (state state' : Array U32 8#usize)
    (group group' : Group) (start : Array U32 8#usize) (steps : U32)
    (h : HeadsEq group.val group'.val) :
    Rel (hash.lanes.run N state group start steps) (hash.lanes.run N state' group' start steps)
      (fun p q => HeadsEq p.val q.val) := by
  unfold hash.lanes.run hash.lanes.run_loop
  refine Rel.loop (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) ?_ ⟨h, rfl⟩
  rintro ⟨a, i⟩ ⟨a', i'⟩ ⟨ha, (rfl : i = i')⟩
  unfold hash.lanes.run_loop.body
  ct_steps_h
  all_goals simp_all

end Ct.Hash
