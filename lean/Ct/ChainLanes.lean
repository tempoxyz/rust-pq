import Ct.Sparse

open Aeneas Aeneas.Std Ct
namespace Ct.Hash
open slhdsa_leak Ct.Util

private theorem read_group {a : Slice Block} {r : Std.core.ops.range.Range Usize}
    {o : Option (Slice Block)} {msg : Str} {x : Slice Block}
    (get : Std.core.slice.Slice.get (Std.core.slice.index.SliceIndexRangeUsizeSlice Block)
      a r = .ok o)
    (he : Std.core.option.Option.expect o msg = .ok x) :
    x.val = a.val.slice r.start.val r.end.val := by
  rw [Ct.Facts.option_expect_ok he] at get
  simp only [Std.core.slice.Slice.get, Std.core.slice.index.SliceIndexRangeUsizeSlice.get] at get
  split at get <;> simp_all
  subst x; exact Slice.from_val _ _

private theorem write_group {a a' : Slice Block} {r : Std.core.ops.range.Range Usize}
    {o o' : Option (Slice Block)} {x x' : Slice Block} {msg : Str}
    {back back' : Option (Slice Block) → Slice Block}
    {eb eb' : Slice Block → Option (Slice Block)}
    {v v' : Group} (ha : HeadsEq a.val a'.val) (hv : HeadsEq v.val v'.val)
    (hp : Std.core.slice.Slice.get_mut (Std.core.slice.index.SliceIndexRangeUsizeSlice Block)
      a r = .ok (o, back))
    (hp' : Std.core.slice.Slice.get_mut (Std.core.slice.index.SliceIndexRangeUsizeSlice Block)
      a' r = .ok (o', back'))
    (he : Std.core.option.Option.expect_mut o msg = .ok (x, eb))
    (he' : Std.core.option.Option.expect_mut o' msg = .ok (x', eb')) :
    HeadsEq (back (eb v.to_slice)).val (back' (eb' v'.to_slice)).val := by
  obtain ⟨ho, se⟩ := Ct.Facts.option_expect_mut_ok he
  obtain ⟨ho', se'⟩ := Ct.Facts.option_expect_mut_ok he'
  have h := (Heads.slice_get_mut_range_ok hp).2.2 x v.to_slice ho
  have h' := (Heads.slice_get_mut_range_ok hp').2.2 x' v'.to_slice ho'
  simp only at se se' h h'
  rw [se, se', h, h']
  simp only [Slice.length, Array.val_to_slice, Heads.length_eq hv]
  split
  · exact Heads.setSlice _ ha hv
  · exact ha

@[ct_rel] theorem lanes_process_loop (N : Usize) (state state' : Array U32 8#usize)
    (blocks blocks' : Slice Block) (start : Slice U32) (steps : U32) (i : Usize)
    (h : HeadsEq blocks.val blocks'.val) :
    Rel (hash.lanes.process_groups_loop N state blocks start steps i)
      (hash.lanes.process_groups_loop N state' blocks' start steps i)
      (fun p q => p.1 = q.1 ∧ HeadsEq p.2.val q.2.val) := by
  unfold hash.lanes.process_groups_loop
  refine Rel.loop (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) ?_ ⟨h, rfl⟩
  rintro ⟨a, j⟩ ⟨a', j'⟩ ⟨ha, (rfl : j = j')⟩
  have hl := Heads.slice_length_eq ha
  unfold hash.lanes.process_groups_loop.body
  simp only [(Ct.Facts.slice_len_congr hl).symm]
  ct_steps_h
  all_goals try (ct_facts; ct_facts_get; simp_all; done)
  · ct_facts
    simp only [slhdsa_leak.lift, Ct.Leak.erase_pure, Array.to_slice_mut, Result.ok.injEq,
      Prod.mk.injEq] at *
    repeat (cases ‹_ ∧ _›)
    subst_vars
    apply Heads.from_slice (HeadsEq.refl _)
    have left := read_group (a := a) ‹_› ‹_›
    have right := read_group (a := a') ‹_› ‹_›
    rw [left, right]
    exact Heads.slice _ _ ha
  · ct_facts
    repeat (cases ‹_ ∧ _›)
    subst_vars
    simp only [CFRel_cont_cont, and_true]
    exact write_group ha ‹_› ‹_› ‹_› ‹_› ‹_›

@[ct_rel] theorem lanes_process_groups (N : Usize) (state state' : Array U32 8#usize)
    (blocks blocks' : Slice Block) (start stop : Slice U32)
    (h : HeadsEq blocks.val blocks'.val) :
    Rel (hash.lanes.process_groups N state blocks start stop)
      (hash.lanes.process_groups N state' blocks' start stop)
      (fun p q => p.1 = q.1 ∧ HeadsEq p.2.val q.2.val) := by
  have hl := Heads.slice_length_eq h
  unfold hash.lanes.process_groups
  simp only [(Ct.Facts.slice_len_congr hl).symm]
  ct_steps

/-- `chain_blocks_portable`: the state and the blocks are secret, except for the blocks'
heads; the chain bounds are public. -/
@[ct_rel] theorem chain_blocks_portable (N : Usize) (state state' : Array U32 8#usize)
    (blocks blocks' : Slice (Array U8 64#usize)) (start e : Slice U32)
    (h : HeadsEq blocks.val blocks'.val) :
    Rel (hash.chain_blocks_portable N state blocks start e)
      (hash.chain_blocks_portable N state' blocks' start e)
      (fun p q => HeadsEq p.val q.val) := by
  have hl := Heads.slice_length_eq h
  unfold hash.chain_blocks_portable
  simp only [(Ct.Facts.slice_len_congr hl).symm]
  ct_steps

end Ct.Hash
