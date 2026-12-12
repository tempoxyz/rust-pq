import Slhdsa.Proofs.Sparse
open Aeneas Aeneas.Std Result

/-! Equal spans take whole batches; variable WOTS+ spans are packed by
step. In either case the prefix returned by
`process_groups` satisfies exactly the scalar tail loop's invariant. -/

namespace slhdsa
namespace ChainLanes

open Sha256Lanes

/-- It is sufficient to know the common span *when* we select the fast
path. Returning zero is always sound: the scalar loop handles every range. -/
private def spans (start stop : Slice U32) (count : Nat) (steps : U32) : Prop :=
  ∀ j < count, (stop.val[j]!).val = (start.val[j]!).val + steps.val

private theorem common_loop_spec (count : Usize) (start stop : Slice U32)
    (hs : count.val ≤ start.length) (he : count.val ≤ stop.length)
    (steps : U32) (i : Usize) (prev : spans start stop i.val steps) :
    hash.lanes.common_steps_loop count start stop i steps ⦃ r =>
      spans start stop r.val steps ⦄ := by
  unfold hash.lanes.common_steps_loop
  apply loop.spec_decr_nat
    (measure := fun (j : Usize) => count.val - j.val)
    (inv := fun j => spans start stop j.val steps)
  · intro j inv
    simp only [hash.lanes.common_steps_loop.body]
    split
    · have hj : j.val < count.val := by scalar_tac
      simp only [get_slice start j (by omega), get_slice stop j (by omega),
        core.option.Option.expect, Result.ofOption, bind_ok]
      split
      · exact (WP.spec_ok _).mpr inv
      · step as ⟨n, hn⟩
        split
        · exact (WP.spec_ok _).mpr inv
        · have eq : n = steps := by scalar_tac
          step as ⟨j1, inc⟩
          refine ⟨?_, by omega⟩
          intro k hk
          by_cases h : k = j.val
          · subst k; scalar_tac
          · exact inv k (by omega)
    · simpa only [WP.spec_ok] using inv
  · exact prev

private theorem common_steps_spec (count : Usize) (start stop : Slice U32)
    (hs : count.val ≤ start.length) (he : count.val ≤ stop.length) :
    hash.lanes.common_steps count start stop ⦃ steps =>
      steps ≠ 0#u32 → spans start stop count.val steps ⦄ := by
  unfold hash.lanes.common_steps
  split
  · simp
  · have h : 8 ≤ count.val := by scalar_tac
    simp only [get_slice start 0#usize (by scalar_tac), get_slice stop 0#usize (by scalar_tac),
      core.option.Option.expect, Result.ofOption, bind_ok]
    split
    · simp
    · step as ⟨steps, hsteps⟩
      step as ⟨i, hi⟩
      have first : spans start stop i.val steps := by
        intro j hj
        rw [show j = 0 by omega]
        scalar_tac
      let* ⟨last, checked⟩ ← common_loop_spec count start stop hs he steps i first
      split
      · rename_i eq
        subst last
        simpa only [WP.spec_ok] using (fun _ => checked : steps ≠ 0#u32 → _)
      · simp

private theorem window_get {α : Type} [Inhabited α] (src : Slice α) (a b : Usize)
    (len : b.val = a.val + 8) (r : Array α 8#usize) (hr : r.val = src.val.slice a.val b.val)
    (j : Nat) (hj : j < 8) :
    r.val[j]! = src.val[a.val + j]! := by
  rw [hr, List.slice, len, Nat.add_sub_cancel_left, getElem!_take_drop _ _ _ _ hj]

private theorem write_group {α : Type} [Inhabited α] (l : List α) (lo : Nat)
    (data : List α) (bound : lo + data.length ≤ l.length) (j : Nat) :
    (l.setSlice! lo data)[j]! =
      if lo ≤ j ∧ j < lo + data.length then data[j - lo]! else l[j]! := by
  by_cases left : j < lo
  · have len : lo ≤ l.length := by omega
    have hj : j < l.length := by omega
    simp [List.setSlice!, List.getElem!_eq_getElem?_getD, List.getElem?_append,
      left, Nat.not_le_of_gt left, len, hj]
  by_cases inside : j < lo + data.length
  · rw [ite_eq_left (by omega)]
    apply List.getElem!_setSlice!_middle
    exact ⟨by omega, by omega, by omega⟩
  · have hm : min data.length (l.length - lo) = data.length := by omega
    have hlen : min lo l.length = lo := by omega
    simp [List.setSlice!, hm, hlen, List.getElem!_eq_getElem?_getD, List.getElem?_append,
      inside, left, show ¬j - lo < data.length by omega,
      show lo + data.length + (j - lo - data.length) = j by omega]

private theorem process_loop_spec (N : Usize) (hN : N.val ≤ 32) (state : Array U32 8#usize)
    (orig : BlockSlice) (start stop : Slice U32) (hs : orig.length ≤ start.length)
    (steps : U32) (span : spans start stop orig.length steps) :
    hash.lanes.process_groups_loop N state orig start steps 0#usize ⦃ r =>
      prefixDone N state orig start stop r.2 r.1 ⦄ := by
  unfold hash.lanes.process_groups_loop
  apply loop.spec_decr_nat
    (measure := fun (p : BlockSlice × Usize) => orig.length - p.2.val)
    (inv := fun p => prefixDone N state orig start stop p.1 p.2)
  · rintro ⟨blocks, i⟩ prev
    simp only [prefixDone] at prev
    obtain ⟨hi, hlen, done, rest⟩ := prev
    simp only [hash.lanes.process_groups_loop.body]
    step as ⟨remaining, hrem⟩
    split
    · have fit : i.val + 8 ≤ orig.length := by scalar_tac
      simp only [step_simps, lift, bind_ok, Array.to_slice_mut]
      step as ⟨last, hlast⟩
      rw [slice_get_range_some start i last (by scalar_tac) (by omega)]
      simp only [core.option.Option.expect, Result.ofOption, bind_ok]
      step as ⟨fromSlice, hf⟩
      rw [slice_get_range_some blocks i last (by scalar_tac) (by omega)]
      simp only [bind_ok]
      step as ⟨groupSlice, hg⟩
      have enough : i.val + 8 ≤ start.val.length := fit.trans hs
      have enough' : i.val + 8 ≤ blocks.val.length := by rw [← hlen] at fit; exact fit
      let fromArr := (Array.repeat 8#usize 0#u32).from_slice fromSlice
      let group := (Array.repeat 8#usize (Array.repeat 64#usize 0#u8)).from_slice groupSlice
      have fromGet : ∀ j < 8, fromArr.val[j]! = start.val[i.val + j]! := by
        apply window_get _ _ _ hlast
        rw [Array.from_slice_val _ _ (by
          rw [hf]; simp [List.slice, hlast]; omega), hf, Slice.from_val]
      have groupGet : ∀ j < 8, group.val[j]! = blocks.val[i.val + j]! := by
        apply window_get _ _ _ hlast
        rw [Array.from_slice_val _ _ (by
          rw [hg]; simp [List.slice, hlast]; omega), hg, Slice.from_val]
      let* ⟨out, hout⟩ ← run_spec N hN state group fromArr steps (by
        intro j hj
        rw [fromGet j hj, ← span _ (by omega)]
        scalar_tac)
      step as ⟨o, back, win, restore⟩
      simp only [win, core_option_expect_mut_some, bind_ok]
      step as ⟨copy, hc⟩
      have len : copy.length = last.val - i.val := by simp [hc, Slice.length, hlast]
      rw [restore copy len, hc]
      have update (j : Nat) :
          (blocks.val.setSlice! i.val out.val)[j]! =
            if i.val ≤ j ∧ j < last.val then out.val[j - i.val]! else blocks.val[j]! := by
        rw [write_group _ _ _ (by simp; scalar_tac)]
        simp [hlast]
      refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
      · simpa [Slice.length] using hlen
      · intro j hj
        simp only [Slice.from_val, Array.val_to_slice, update]
        by_cases lt : j < i.val
        · rw [ite_eq_right (by omega)]; exact done j lt
        · have idx : j - i.val < 8 := by omega
          rw [ite_eq_left (by omega), hout _ idx, groupGet _ idx, fromGet _ idx,
            Nat.add_sub_of_le (by omega), rest j (by omega), span j (by omega)]
      · intro j hj
        simp only [Slice.from_val, Array.val_to_slice, update, ite_eq_right (by omega :
          ¬(i.val ≤ j ∧ j < last.val))]
        exact rest j (by omega)
    · simp only [WP.spec_ok]
      exact ⟨hi, hlen, done, rest⟩
  · exact ⟨by simp, rfl, fun _ h => by simp at h, fun _ _ => rfl⟩

theorem process_groups_spec (N : Usize) (hN : N.val ≤ 32) (state : Array U32 8#usize)
    (blocks : BlockSlice) (start stop : Slice U32)
    (hs : blocks.length ≤ start.length) (he : blocks.length ≤ stop.length) :
    hash.lanes.process_groups N state blocks start stop ⦃ r =>
      prefixDone N state blocks start stop r.2 r.1 ⦄ := by
  unfold hash.lanes.process_groups
  let* ⟨steps, span⟩ ← common_steps_spec (Slice.len blocks) start stop hs he
  split
  · exact Sparse.process_spec N hN state blocks start stop hs he
  · exact process_loop_spec N hN state blocks start stop hs steps (span (by assumption))

end ChainLanes

/-- `chain_blocks_portable`: block `i` takes the steps `start[i]`, …, `end[i] − 1`. -/
theorem chain_blocks_portable_spec (N : Usize) (hN : N.val ≤ 32) (state : Array U32 8#usize) (blocks : Slice (Array U8 64#usize))
    (start «end» : Slice U32)
    (hs : blocks.length ≤ start.length) (he : blocks.length ≤ «end».length) :
    hash.chain_blocks_portable N state blocks start «end» ⦃ r =>
      r.length = blocks.length ∧ ∀ i, i < blocks.length → bytes (r.val[i]!).val =
        runBlock N.val (wv state.val) (bytes (blocks.val[i]!).val) (start.val[i]!).val («end».val[i]!).val ⦄ := by
  unfold hash.chain_blocks_portable
  have hc1 : Slice.len blocks ≤ Slice.len start := by scalar_tac
  have hc2 : Slice.len blocks ≤ Slice.len «end» := by scalar_tac
  simp only [massert, ge_iff_le, hc1, hc2, decide_true, ↓reduceIte, bind_ok]
  let* ⟨i, rest, h⟩ ← ChainLanes.process_groups_spec N hN state blocks start «end» hs he
  exact chain_blocks_loop0_spec N hN state blocks start «end» hs he rest i h.1 h.2.1 h.2.2.1 h.2.2.2

end slhdsa
