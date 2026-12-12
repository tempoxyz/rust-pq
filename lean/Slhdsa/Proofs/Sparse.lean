import Slhdsa.Proofs.ChainGroup

/-! Variable WOTS+ chains, packed by step. The positions selected for a
batch cover exactly the live blocks of the scanned interval. The batch
reads a snapshot of those blocks, so even the order of writes is immaterial. -/

open Aeneas Aeneas.Std Result
namespace slhdsa.ChainLanes.Sparse
open Sha256Lanes

private abbrev Positions := Array Usize 8#usize

private abbrev live (start stop : Slice U32) (t : U32) (j : Nat) : Prop :=
  (start.val[j]!).val ≤ t.val ∧ t.val < (stop.val[j]!).val

private def chosen (idx : Positions) (n j : Nat) : Prop :=
  ∃ k < n, (idx.val[k]!).val = j

private def selected (start stop : Slice U32) (t : U32) (lo hi count : Nat)
    (idx : Positions) (n : Nat) : Prop :=
  lo ≤ hi ∧ hi ≤ count ∧ n ≤ 8 ∧ n ≤ hi - lo ∧
    ∀ j, chosen idx n j ↔ lo ≤ j ∧ j < hi ∧ live start stop t j

private theorem live_eq (lo hi t : U32) :
    hash.lanes.sparse.live lo hi t = ok (decide (lo ≤ t) && decide (t < hi)) := by
  unfold hash.lanes.sparse.live
  split <;> simp_all

private theorem select_spec (lo count : Usize) (start stop : Slice U32) (t : U32)
    (lt : lo.val < count.val) (hs : count.val ≤ start.length) (he : count.val ≤ stop.length) :
    hash.lanes.sparse.select lo count start stop t ⦃ p =>
      lo.val < p.2.2.val ∧ selected start stop t lo.val p.2.2.val count.val p.1 p.2.1.val ⦄ := by
  unfold hash.lanes.sparse.select hash.lanes.sparse.select_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Usize × Positions × Usize) => count.val - p.1.val)
    (inv := fun p => selected start stop t lo.val p.1.val count.val p.2.1 p.2.2.val)
  · rintro ⟨i, idx, n⟩ inv
    simp only at inv
    obtain ⟨hi, last, hn, size, cover⟩ := inv
    simp only [hash.lanes.sparse.select_loop.body]
    split
    · have room : i.val < count.val := by scalar_tac
      split
      · have free : n.val < 8 := by scalar_tac
        simp only [step_simps, live_eq, lift, bind_ok, get_slice start i (by omega),
          get_slice stop i (by omega), Array.to_slice_mut, get_array_mut idx n free,
          core.option.Option.expect, Result.ofOption, core_option_expect_mut_some,
          array_from_slice_set_opt]
        let flag := core.convert.num.FromUsizeBool.from
          (decide (start.val[i.val]! ≤ t) && decide (t < stop.val[i.val]!))
        have flag_eq : flag.val = if live start stop t i.val then 1 else 0 := by
          simp [flag, core.convert.num.FromUsizeBool.from, live, UScalar.le_equiv, UScalar.lt_equiv]
          split <;> simp
        have small : flag.val ≤ 1 := by rw [flag_eq]; split <;> simp
        step as ⟨n1, inc⟩
        step as ⟨i1, next⟩
        change n1.val = n.val + flag.val at inc
        refine ⟨⟨by omega, by omega, by omega, by omega, ?_⟩, by omega⟩
        intro j
        have cases : chosen (idx.set n i) n1.val j ↔
            chosen idx n.val j ∨ j = i.val ∧ live start stop t i.val := by
          rw [flag_eq] at inc
          constructor
          · rintro ⟨k, hk, eq⟩
            rw [get_set _ _ _ free] at eq
            split at eq
            · exact Or.inr ⟨eq.symm, by split at inc <;> first | assumption | omega⟩
            · exact Or.inl ⟨k, by split at inc <;> omega, eq⟩
          · rintro (⟨k, hk, eq⟩ | ⟨rfl, hit⟩)
            · refine ⟨k, by omega, ?_⟩
              rw [get_set _ _ _ free, ite_eq_right (by omega)]
              exact eq
            · rw [ite_eq_left hit] at inc
              exact ⟨n.val, by omega, by rw [get_set idx n i free, ite_eq_left rfl]⟩
        rw [cases, cover]
        by_cases eq : j = i.val
        · subst j; simp [hi, next]
        · simp [eq, show j < i1.val ↔ j < i.val by omega]
      · simp only [WP.spec_ok]
        exact ⟨by scalar_tac, hi, last, hn, size, cover⟩
    · simp only [WP.spec_ok]
      exact ⟨by scalar_tac, hi, last, hn, size, cover⟩
  · simp [selected, chosen, lt.le]
    omega

private theorem bounded_loop_spec (s : Slice U32) :
    hash.lanes.sparse.bounded_loop ⟨s, 0⟩ ⦃ b =>
      b = true → ∀ j < s.length, (s.val[j]!).val ≤ 15 ⦄ := by
  unfold hash.lanes.sparse.bounded_loop
  apply loop.spec_decr_nat
    (measure := fun (it : core.slice.iter.Iter U32) => s.length - it.i)
    (inv := fun it => it.slice = s ∧ it.i ≤ s.length ∧ ∀ j < it.i, (s.val[j]!).val ≤ 15)
  · rintro ⟨a, k⟩ ⟨eq, le, prior⟩
    simp only at eq le prior
    subst a
    simp only [hash.lanes.sparse.bounded_loop.body, core.slice.iter.IteratorSliceIter.next]
    split
    · rename_i h
      have hk : k < s.length := by simpa [Slice.length, Slice.len] using h
      simp only [bind_ok, params.W, step_simps, uncurry]
      split
      · simp
      · simp only [WP.spec_ok]
        refine ⟨trivial, by omega, ?_, by omega⟩
        intro j hj
        by_cases eq : j = k
        · subst j; rw [getElem!_eq _ _ hk]; change (s[k]'hk).val ≤ 15; scalar_tac
        · exact prior j (by omega)
    · have eq : k = s.length := by scalar_tac
      simpa [eq] using (fun _ => prior : true = true → _)
  · simp

private theorem bounded_spec (count : Usize) (stop : Slice U32) (he : count.val ≤ stop.length) :
    hash.lanes.sparse.bounded count stop ⦃ b =>
      b = true → ∀ j < count.val, (stop.val[j]!).val ≤ 15 ⦄ := by
  unfold hash.lanes.sparse.bounded
  split
  · simp
  · rw [slice_get_range_some stop 0#usize count (by scalar_tac) he]
    simp only [core.option.Option.expect, Result.ofOption, bind_ok,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    apply WP.spec_mono (bounded_loop_spec _)
    intro b h yes j hj
    have bound : count.val ≤ stop.val.length := he
    have hj' : j < stop.val.length := by omega
    specialize h yes j (by simp [Slice.length, List.slice]; omega)
    simpa [List.slice, getElem!_pos, hj, hj'] using h

private theorem nextLane (it : core.ops.range.Range Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize it ⦃ x it' =>
      (if it.start.val < it.end.val then x = some it.start ∧ it'.start.val = it.start.val + 1
       else x = none ∧ it'.start = it.start) ∧ it'.end = it.end ⦄ :=
  core.iter.range.IteratorRange.next_UScalar_spec
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl) (fun _ _ => rfl) it

private theorem nextStep (it : core.ops.range.Range U32) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 it ⦃ x it' =>
      (if it.start.val < it.end.val then x = some it.start ∧ it'.start.val = it.start.val + 1
       else x = none ∧ it'.start = it.start) ∧ it'.end = it.end ⦄ :=
  core.iter.range.IteratorRange.next_UScalar_spec
    (cloneInst := core.clone.CloneU32) (partialOrdInst := core.cmp.PartialOrdU32)
    (fun _ => rfl) (fun _ _ => rfl) it

private def pos (idx : Positions) (j : Nat) := (idx.val[j]!).val

private theorem gather_spec (blocks : BlockSlice) (idx : Positions) (n : Usize)
    (hn : n.val ≤ 8) (fit : ∀ k < n.val, pos idx k < blocks.length) :
    hash.lanes.sparse.gather blocks idx n ⦃ g =>
      ∀ k < n.val, g.val[k]! = blocks.val[pos idx k]! ⦄ := by
  unfold hash.lanes.sparse.gather hash.lanes.sparse.gather_loop
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Usize × Group) => n.val - p.1.start.val)
    (inv := fun p => p.1.end = n ∧ p.1.start.val ≤ n.val ∧
      ∀ k < p.1.start.val, p.2.val[k]! = blocks.val[pos idx k]!)
  · rintro ⟨it, g⟩ ⟨stop, bound, prior⟩
    simp only at stop bound prior
    unfold hash.lanes.sparse.gather_loop.body
    let* ⟨o, it', h, he⟩ ← nextLane it
    rw [stop] at h he
    split at h
    · rename_i more
      have room := fit it.start.val more
      have lt : it.start.val < 8 := by omega
      obtain ⟨rfl, inc⟩ := h
      simp only [step_simps, lift, bind_ok, Array.to_slice_mut, get_array idx it.start lt,
        get_slice blocks _ room, get_array_mut g it.start lt,
        core.option.Option.expect, Result.ofOption, core_option_expect_mut_some,
        array_from_slice_set_opt]
      refine ⟨he, by omega, ?_, by omega⟩
      intro k hk
      rw [get_set _ _ _ lt]
      split
      · subst k; rfl
      · exact prior k (by omega)
    · obtain ⟨rfl, _⟩ := h
      simp only [WP.spec_ok]
      exact fun k hk => prior k (by omega)
  · simp

private theorem scatter_spec (blocks : BlockSlice) (idx : Positions) (n : Usize) (g : Group)
    (hn : n.val ≤ 8) (fit : ∀ k < n.val, pos idx k < blocks.length)
    (f : Nat → Spec.Bytes) (good : ∀ k < n.val, bytes (g.val[k]!).val = f (pos idx k)) :
    hash.lanes.sparse.scatter blocks idx n g ⦃ out =>
      out.length = blocks.length ∧ ∀ j,
        (chosen idx n.val j → bytes (out.val[j]!).val = f j) ∧
        (¬chosen idx n.val j → out.val[j]! = blocks.val[j]!) ⦄ := by
  unfold hash.lanes.sparse.scatter hash.lanes.sparse.scatter_loop
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Usize × BlockSlice) => n.val - p.1.start.val)
    (inv := fun p => p.1.end = n ∧ p.1.start.val ≤ n.val ∧ p.2.length = blocks.length ∧
      ∀ j, (chosen idx p.1.start.val j → bytes (p.2.val[j]!).val = f j) ∧
        (¬chosen idx p.1.start.val j → p.2.val[j]! = blocks.val[j]!))
  · rintro ⟨it, b⟩ ⟨stop, bound, len, prior⟩
    simp only at stop bound len prior
    unfold hash.lanes.sparse.scatter_loop.body
    let* ⟨o, it', h, he⟩ ← nextLane it
    rw [stop] at h he
    split at h
    · rename_i more
      have room : pos idx it.start.val < b.length := by rw [len]; exact fit _ more
      have lt : it.start.val < 8 := by omega
      obtain ⟨rfl, inc⟩ := h
      let i := idx.val[it.start.val]!
      have hi : i.val < b.length := room
      simp only [step_simps, lift, bind_ok, get_array idx it.start lt, get_array g it.start lt,
        core.option.Option.expect, Result.ofOption, slice_get_mut_usize_some b (idx.val[it.start.val]!) hi,
        core_option_expect_mut_some]
      rw [show idx.val[it.start.val]! = i from rfl]
      refine ⟨he, by omega, ?_, ?_, by omega⟩
      · simpa [Slice.length] using len
      intro j
      have ch : chosen idx it'.start.val j ↔ chosen idx it.start.val j ∨ j = i.val := by
        constructor
        · rintro ⟨k, hk, eq⟩
          by_cases h : k = it.start.val
          · subst k; exact Or.inr eq.symm
          · exact Or.inl ⟨k, by omega, eq⟩
        · rintro (⟨k, hk, eq⟩ | rfl)
          · exact ⟨k, by omega, eq⟩
          · exact ⟨it.start.val, by omega, rfl⟩
      simp only [ch, slice_set_opt_some_val]
      by_cases eq : j = i.val
      · subst j
        have bound : i.val < b.val.length := hi
        simp only [or_true, not_true_eq_false, false_implies, and_true, true_implies,
          List.getElem!_eq_getElem?_getD, List.getElem?_set, ite_true, bound, Option.getD_some]
        simpa [pos, i] using good it.start.val more
      · simpa [eq, List.getElem!_eq_getElem?_getD] using prior j
    · obtain ⟨rfl, _⟩ := h
      simp only [WP.spec_ok]
      rw [show it.start.val = n.val by omega] at prior
      exact ⟨len, prior⟩
  · simp [chosen]

private def atStep (N : Usize) (state : Array U32 8#usize) (t : U32)
    (blocks : BlockSlice) (j : Nat) :=
  stepBlock N.val (wv state.val) (bytes (blocks.val[j]!).val) t.val

private def through (N : Usize) (state : Array U32 8#usize) (start stop : Slice U32) (t : U32)
    (orig blocks : BlockSlice) (i : Nat) : Prop :=
  blocks.length = orig.length ∧ ∀ j, bytes (blocks.val[j]!).val =
    if j < i ∧ live start stop t j then atStep N state t orig j else bytes (orig.val[j]!).val

private theorem wave_spec (N : Usize) (hN : N.val ≤ 32) (state : Array U32 8#usize)
    (orig : BlockSlice) (start stop : Slice U32) (t : U32) (ht : t.val < 15)
    (hs : orig.length ≤ start.length) (he : orig.length ≤ stop.length) :
    hash.lanes.sparse.wave N state orig start stop t ⦃ out =>
      through N state start stop t orig out orig.length ⦄ := by
  unfold hash.lanes.sparse.wave hash.lanes.sparse.wave_loop
  apply loop.spec_decr_nat
    (measure := fun (p : BlockSlice × Usize) => orig.length - p.2.val)
    (inv := fun p => p.2.val ≤ orig.length ∧ through N state start stop t orig p.1 p.2.val)
  · rintro ⟨b, i⟩ ⟨hi, len, prior⟩
    simp only at hi len prior
    simp only [hash.lanes.sparse.wave_loop.body]
    split
    · let* ⟨idx, used, next, advance, take⟩ ← select_spec i (Slice.len b) start stop t
        (by scalar_tac) (by scalar_tac) (by scalar_tac)
      obtain ⟨_, bound, width, _, cover⟩ := take
      have limit : next.val ≤ orig.length := by scalar_tac
      split
      · have fit : ∀ k < used.val, pos idx k < b.length := by
          intro k hk
          have mx := ((cover (pos idx k)).mp ⟨k, hk, rfl⟩).2.1
          scalar_tac
        let* ⟨g, loads⟩ ← gather_spec b idx used width fit
        have rep (j : Nat) (hj : j < 8) : (Array.repeat 8#usize t).val[j]! = t := by
          rw [Array.repeat_val, getElem!_eq _ _ (by simp; omega), List.getElem_replicate]
        let* ⟨out, digests⟩ ← run_spec N hN state g (Array.repeat 8#usize t) 1#u32
          (by
            intro j hj
            rw [rep j hj]
            scalar_tac)
        have good : ∀ k < used.val, bytes (out.val[k]!).val = atStep N state t orig (pos idx k) := by
          intro k hk
          have lo := ((cover (pos idx k)).mp ⟨k, hk, rfl⟩).1
          rw [digests k (by omega), loads k hk, rep k (by omega), prior, ite_eq_right (by omega)]
          simpa only [show (1#u32).val = 1 by simp, atStep] using
            runBlock_one N.val (wv state.val) (bytes (orig.val[pos idx k]!).val) t.val
        let* ⟨b', len', stores⟩ ← scatter_spec b idx used out width fit _ good
        refine ⟨limit, ⟨len'.trans len, ?_⟩, by omega⟩
        intro j
        by_cases yes : chosen idx used.val j
        · have hit := (cover j).mp yes
          rw [ite_eq_left hit.2]
          exact (stores j).1 yes
        · rw [(stores j).2 yes, prior]
          have iff : (j < next.val ∧ live start stop t j) ↔ (j < i.val ∧ live start stop t j) := by
            rw [cover] at yes
            exact ⟨fun h => ⟨by by_contra! no; exact yes ⟨no, h⟩, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
          simp only [iff]
      · rename_i empty
        have zero : used.val = 0 := by scalar_tac
        simp only [WP.spec_ok]
        refine ⟨limit, ⟨len, ?_⟩, by omega⟩
        intro j
        rw [prior]
        have no : ¬chosen idx used.val j := by simp [chosen, zero]
        rw [cover] at no
        have iff : (j < next.val ∧ live start stop t j) ↔ (j < i.val ∧ live start stop t j) :=
          ⟨fun h => ⟨by by_contra! ge; exact no ⟨ge, h⟩, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
        simp only [iff]
    · simp only [WP.spec_ok]
      have eq : i.val = orig.length := by scalar_tac
      exact ⟨len, eq ▸ prior⟩
  · simp [through]

/-- A step outside the requested half-open interval is the identity. -/
private theorem tick (n : Nat) (state : List Spec.SHA256.Word) (b : Spec.Bytes) (s e t : Nat) :
    runBlock n state b s (min (t + 1) e) =
      if s ≤ t ∧ t < e then stepBlock n state (runBlock n state b s (min t e)) t
      else runBlock n state b s (min t e) := by
  by_cases last : e ≤ t
  · rw [ite_eq_right (by omega), min_eq_right (by omega), min_eq_right last]
  rw [min_eq_left (by omega), min_eq_left (by omega)]
  split
  · have same := runBlock_succ n state b s (t - s)
    rwa [← Nat.add_assoc, Nat.add_sub_of_le (by omega)] at same
  · rw [runBlock_le _ _ _ _ _ (by omega), runBlock_le _ _ _ _ _ (by omega)]

theorem process_spec (N : Usize) (hN : N.val ≤ 32) (state : Array U32 8#usize)
    (orig : BlockSlice) (start stop : Slice U32)
    (hs : orig.length ≤ start.length) (he : orig.length ≤ stop.length) :
    hash.lanes.sparse.process N state orig start stop ⦃ r =>
      prefixDone N state orig start stop r.2 r.1 ⦄ := by
  unfold hash.lanes.sparse.process
  let* ⟨b, bound⟩ ← bounded_spec (Slice.len orig) stop he
  split
  · rename_i yes
    have limits : ∀ j < orig.length, (stop.val[j]!).val ≤ 15 := bound yes
    simp only [params.W]
    step as ⟨last, endAt⟩
    have hl : last.val = 15 := by scalar_tac
    have loopDone : hash.lanes.sparse.process_loop N {start := 0#u32, «end» := last}
        state orig start stop ⦃ out => prefixDone N state orig start stop out out.len ⦄ := by
      unfold hash.lanes.sparse.process_loop
      apply loop.spec_decr_nat
        (measure := fun (p : core.ops.range.Range U32 × BlockSlice) => 15 - p.1.start.val)
        (inv := fun p => p.1.end.val = 15 ∧ p.1.start.val ≤ 15 ∧ p.2.length = orig.length ∧
          ∀ j < orig.length, bytes (p.2.val[j]!).val =
            runBlock N.val (wv state.val) (bytes (orig.val[j]!).val)
              (start.val[j]!).val (min p.1.start.val (stop.val[j]!).val))
      · rintro ⟨it, blocks⟩ ⟨stopAt, le, len, prior⟩
        simp only at stopAt le len prior
        simp only [hash.lanes.sparse.process_loop.body]
        let* ⟨o, it', h, heq⟩ ← nextStep it
        rw [stopAt] at h
        split at h
        · rename_i m
          obtain ⟨rfl, inc⟩ := h
          let* ⟨out, result⟩ ← wave_spec N hN state blocks start stop it.start m (by omega) (by omega)
          obtain ⟨size, applyStep⟩ := result
          refine ⟨by rw [heq, stopAt], by omega, size.trans len, ?_, by omega⟩
          intro j hj
          rw [applyStep j, inc, tick, len]
          simp only [hj, true_and]
          unfold atStep live
          rw [prior j hj]
        · obtain ⟨rfl, _⟩ := h
          simp only [WP.spec_ok, prefixDone]
          have eq : it.start.val = 15 := by omega
          refine ⟨by scalar_tac, len, ?_, ?_⟩
          · intro j hj
            have fits : j < orig.length := by scalar_tac
            rw [prior j fits, eq, min_eq_right (limits _ fits)]
          · intro j hj
            have a : blocks.val.length ≤ j := by scalar_tac
            have b : orig.val.length ≤ j := by scalar_tac
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none a, List.getElem?_eq_none b]
      · simp [hl, runBlock]
    let* ⟨out, done⟩ ← loopDone
    exact done
  · simp [prefixDone]
end slhdsa.ChainLanes.Sparse
