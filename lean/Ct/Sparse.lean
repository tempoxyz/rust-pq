import Ct.ChainGroup

/-! The live positions are computed entirely from public data. Gathering,
hashing, and scattering at these same positions preserve the public heads. -/

open Aeneas Aeneas.Std Ct

namespace Ct.Hash
open slhdsa_leak Ct.Util

private abbrev Positions := Array Usize 8#usize

private theorem read_at {a a' : Slice Block} {i : Usize} {o o' : Option Block}
    {b b' : Block} {msg : Str} (h : HeadsEq a.val a'.val)
    (get : Std.core.slice.Slice.get (Std.core.slice.index.SliceIndexUsizeSlice Block) a i = .ok o)
    (get' : Std.core.slice.Slice.get (Std.core.slice.index.SliceIndexUsizeSlice Block) a' i = .ok o')
    (he : Std.core.option.Option.expect o msg = .ok b)
    (he' : Std.core.option.Option.expect o' msg = .ok b') : HeadEq b b' := by
  rw [Ct.Facts.option_expect_ok he] at get
  rw [Ct.Facts.option_expect_ok he'] at get'
  simp only [Std.core.slice.Slice.get,
    Std.core.slice.index.Usize.get, Result.ok.injEq, Slice.getElem?_Usize_eq] at get get'
  exact Heads.headEq_of_getElem?_eq_some h get get'

private theorem write_at {a a' : Slice Block} {i : Usize} {o o' : Option Block}
    {b b' : Block} {msg : Str} {back back' : Option Block → Slice Block}
    {eb eb' : Block → Option Block} {x x' : Block}
    (h : HeadsEq a.val a'.val) (hx : HeadEq x x')
    (hp : Std.core.slice.Slice.get_mut (Std.core.slice.index.SliceIndexUsizeSlice Block)
      a i = .ok (o, back))
    (hp' : Std.core.slice.Slice.get_mut (Std.core.slice.index.SliceIndexUsizeSlice Block)
      a' i = .ok (o', back'))
    (he : Std.core.option.Option.expect_mut o msg = .ok (b, eb))
    (he' : Std.core.option.Option.expect_mut o' msg = .ok (b', eb')) :
    HeadsEq (back (eb x)).val (back' (eb' x')).val := by
  have put := (Heads.slice_get_mut_usize_ok hp).2.2 x
  have put' := (Heads.slice_get_mut_usize_ok hp').2.2 x'
  have someX := (Ct.Facts.option_expect_mut_ok he).2 x
  have someX' := (Ct.Facts.option_expect_mut_ok he').2 x'
  simp only at put put' someX someX'
  rw [someX, someX', put, put']
  exact Heads.set _ h hx

@[ct_rel] theorem gather (a a' : Slice Block) (idx : Positions) (n : Usize)
    (h : HeadsEq a.val a'.val) :
    Rel (hash.lanes.sparse.gather a idx n) (hash.lanes.sparse.gather a' idx n)
      (fun g g' => HeadsEq g.val g'.val) := by
  unfold hash.lanes.sparse.gather hash.lanes.sparse.gather_loop
  refine Rel.loop (fun p q => p.1 = q.1 ∧ HeadsEq p.2.val q.2.val) ?_ ⟨rfl, .refl _⟩
  rintro ⟨it, g⟩ ⟨it', g'⟩ ⟨(rfl : it = it'), hg⟩
  have hl := Heads.slice_length_eq h
  unfold hash.lanes.sparse.gather_loop.body
  refine Rel.bind_refl fun ⟨o, next⟩ _ => ?_
  refine Rel.matchOpt rfl (fun _ _ => ?_) ?_
  · ct_steps
    exact hg
  · rintro j k h1 h2
    obtain rfl := Option.some.inj (h1.symm.trans h2)
    ct_steps_h
    simp only [CFRel_cont_cont, true_and]
    have hb := read_at h ‹_› ‹_› ‹_› ‹_›
    exact (Heads.get_mut_expect_back hg ‹_› ‹_› ‹_› ‹_›).1 _ _ hb

@[ct_rel] theorem scatter (a a' : Slice Block) (idx : Positions) (n : Usize) (g g' : Group)
    (h : HeadsEq a.val a'.val) (hg : HeadsEq g.val g'.val) :
    Rel (hash.lanes.sparse.scatter a idx n g) (hash.lanes.sparse.scatter a' idx n g')
      (fun b b' => HeadsEq b.val b'.val) := by
  unfold hash.lanes.sparse.scatter hash.lanes.sparse.scatter_loop
  refine Rel.loop (fun p q => p.1 = q.1 ∧ HeadsEq p.2.val q.2.val) ?_ ⟨rfl, h⟩
  rintro ⟨it, b⟩ ⟨it', b'⟩ ⟨(rfl : it = it'), hb⟩
  have hl := Heads.slice_length_eq hb
  unfold hash.lanes.sparse.scatter_loop.body
  refine Rel.bind_refl fun ⟨o, next⟩ _ => ?_
  refine Rel.matchOpt rfl (fun _ _ => ?_) ?_
  · ct_steps
    exact hb
  · rintro j k h1 h2
    obtain rfl := Option.some.inj (h1.symm.trans h2)
    ct_steps_h
    simp only [CFRel_cont_cont, true_and]
    have heads : HeadsEq g.to_slice.val g'.to_slice.val := by simpa using hg
    have value := read_at heads ‹_› ‹_› ‹_› ‹_›
    exact write_at hb value ‹_› ‹_› ‹_› ‹_›

@[ct_rel] theorem wave (N : Usize) (state state' : Array U32 8#usize)
    (a a' : Slice Block) (start stop : Slice U32) (t : U32)
    (h : HeadsEq a.val a'.val) :
    Rel (hash.lanes.sparse.wave N state a start stop t)
      (hash.lanes.sparse.wave N state' a' start stop t)
      (fun b b' => HeadsEq b.val b'.val) := by
  unfold hash.lanes.sparse.wave hash.lanes.sparse.wave_loop
  refine Rel.loop (fun p q => HeadsEq p.1.val q.1.val ∧ p.2 = q.2) ?_ ⟨h, rfl⟩
  rintro ⟨b, j⟩ ⟨b', j'⟩ ⟨hb, (rfl : j = j')⟩
  have hl := Heads.slice_length_eq hb
  unfold hash.lanes.sparse.wave_loop.body
  simp only [(Ct.Facts.slice_len_congr hl).symm]
  ct_steps_h
  all_goals simp_all

@[ct_rel] theorem waves (N : Usize) (it : Std.core.ops.range.Range U32)
    (state state' : Array U32 8#usize) (a a' : Slice Block) (start stop : Slice U32)
    (h : HeadsEq a.val a'.val) :
    Rel (hash.lanes.sparse.process_loop N it state a start stop)
      (hash.lanes.sparse.process_loop N it state' a' start stop)
      (fun b b' => HeadsEq b.val b'.val) := by
  unfold hash.lanes.sparse.process_loop
  refine Rel.loop (fun p q => p.1 = q.1 ∧ HeadsEq p.2.val q.2.val) ?_ ⟨rfl, h⟩
  rintro ⟨r, b⟩ ⟨r', b'⟩ ⟨(rfl : r = r'), hb⟩
  unfold hash.lanes.sparse.process_loop.body
  refine Rel.bind_refl fun ⟨o, next⟩ _ => ?_
  refine Rel.matchOpt rfl (fun _ _ => ?_) ?_
  · ct_steps
    exact hb
  · rintro j k h1 h2
    obtain rfl := Option.some.inj (h1.symm.trans h2)
    ct_steps_h
    simp_all

@[ct_rel] theorem sparse_process (N : Usize) (state state' : Array U32 8#usize)
    (a a' : Slice Block) (start stop : Slice U32) (h : HeadsEq a.val a'.val) :
    Rel (hash.lanes.sparse.process N state a start stop)
      (hash.lanes.sparse.process N state' a' start stop)
      (fun p q => p.1 = q.1 ∧ HeadsEq p.2.val q.2.val) := by
  have hl := Heads.slice_length_eq h
  unfold hash.lanes.sparse.process
  simp only [(Ct.Facts.slice_len_congr hl).symm]
  ct_steps_h
  all_goals simp_all
  exact Ct.Facts.slice_len_congr (Heads.slice_length_eq ‹_›)

end Ct.Hash
