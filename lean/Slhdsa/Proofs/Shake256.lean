import Slhdsa.Proofs.ShakeWords
open Aeneas Aeneas.Std Result
namespace slhdsa.Keccak

def view (s : shake256.Sponge) := (words s.lanes, s.pos.val)

private theorem words_set {n : Usize} (a : Array U64 n) (i : Usize) (v : U64) :
    words (a.set i v) = (words a).setIfInBounds i.val v.bv := by
  apply _root_.Array.ext
  · simp [words]
  · intro j h1 h2
    simp only [words, Array.set_val_eq, List.getElem_toArray, List.getElem_map,
      List.getElem_set, _root_.Array.getElem_setIfInBounds]
    split <;> simp_all

private theorem words_eq_set {n : Usize} (a b : Array U64 n) (i : Usize) (v : U64)
    (h : b.val = a.val.set i.val v) : words b = (words a).setIfInBounds i.val v.bv := by
  have : b = a.set i v := Aeneas.Std.Array.ext _ _ (by rw [h, Array.set_val_eq])
  rw [this, words_set]

@[step] theorem new_spec : shake256.Sponge.new ⦃ s => view s = Spec.Keccak.initial ∧ s.pos.val < 136 ⦄ := by
  simp [shake256.Sponge.new, view, words, Spec.Keccak.initial, Array.repeat_val]
  rfl

private theorem absorb_loop_spec (data : Slice U8) (s : shake256.Sponge) (i : Usize)
    (hi : i.val ≤ data.length) (hs : s.pos.val < 136) :
    shake256.Sponge.absorb_loop1 s data i ⦃ out =>
      view out = ((bytes data.val).drop i.val).foldl Spec.Keccak.feed (view s) ∧ out.pos.val < 136 ⦄ := by
  let target := ((bytes data.val).drop i.val).foldl Spec.Keccak.feed (view s)
  unfold shake256.Sponge.absorb_loop1
  apply loop.spec_decr_nat
    (measure := fun (p : shake256.Sponge × Usize) => data.length - p.2.val)
    (inv := fun p => p.2.val ≤ data.length ∧ p.1.pos.val < 136 ∧
      ((bytes data.val).drop p.2.val).foldl Spec.Keccak.feed (view p.1) = target)
  · rintro ⟨state,k⟩ ⟨hk,hpos,acc⟩
    simp only at hk hpos acc
    simp only [shake256.Sponge.absorb_loop1.body, step_simps]
    spec_split
    · have hkd : k.val < data.val.length := by scalar_tac
      rw [← List.getElem_cons_drop (show k.val < (bytes data.val).length by simpa),
        List.foldl_cons] at acc
      simp only [bytes, List.getElem_map] at acc
      step*
      rw [slice_get_mut_usize_some s i6 (by simp [Slice.length, s_post]; scalar_tac)]
      simp only [core.option.Option.expect_mut, bind_ok]
      step*
      have hs6 : (s.val[state.pos.val / 8]'(by simp [s_post]; scalar_tac)) =
          state.lanes.val[state.pos.val / 8]'(by scalar_tac) := by
        simp only [s_post]
      have inLane : words (to_slice_mut_back (s.set_opt i6 (some i8))) =
          Spec.Keccak.xorByte (words state.lanes) state.pos.val (data.val[k.val]).bv := by
        rw [words_eq_set state.lanes _ i6 i8
          (set_back state.lanes s to_slice_mut_back i6 i8 s_post to_slice_mut_back_post),
          Spec.Keccak.xorByte]
        simp only [i6_post, i8_post1, hs6, v_post1, i5_post, i4_post, i3_post1, i2_post,
          UScalar.cast_bv_eq]
        have hget := words_get state.lanes (state.pos.val/8) (by scalar_tac)
        rw [hget, Nat.mul_comm]
      have next (s' : shake256.Sponge) (eq : view s' = Spec.Keccak.feed (view state) (data.val[k.val]).bv) :
          ((bytes data.val).drop (k.val+1)).foldl Spec.Keccak.feed (view s') = target := by
        simpa only [eq, bytes] using acc
      by_cases boundary : i9 = shake256.RATE
      · simp only [boundary, ↓reduceIte]
        step as ⟨ a2, a2_post ⟩
        step*
        have he : state.pos.val + 1 = 136 := by rw [← i9_post, boundary]; simp [shake256.RATE]
        refine ⟨by scalar_tac, by simp, ?_, by scalar_tac⟩
        rw [i11_post]
        apply next
        simp [view, Spec.Keccak.feed, he, a2_post, inLane]
      · simp only [boundary, ↓reduceIte, bind_ok, uncurry]
        step*
        have he : state.pos.val + 1 ≠ 136 := by
          intro bad; apply boundary; apply UScalar.eq_of_val_eq; rw [i9_post, bad]; simp [shake256.RATE]
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        rw [i11_post]
        apply next
        simp [view, Spec.Keccak.feed, inLane, i9_post, he]
    · simp only [step_simps]
      have endAt : k.val = data.val.length := by scalar_tac
      have stop : (bytes data.val).drop k.val = [] := List.drop_eq_nil_of_le (by simp [endAt])
      simpa only [stop, List.foldl_nil, target] using And.intro acc hpos
  · exact ⟨hi, hs, rfl⟩

private theorem can_absorb_lanes_spec (s : shake256.Sponge) (len : Usize) (hs : s.pos.val < 136) :
    shake256.Sponge.can_absorb_lanes s len ⦃ b => b = true →
      s.pos.val % 8 = 0 ∧ len.val % 8 = 0 ∧ s.pos.val + len.val < 136 ⦄ := by
  unfold shake256.Sponge.can_absorb_lanes
  simp only [shake256.RATE]
  step*

/-- Every full input lane is the same as eight byte feeds. Since the
field ends strictly before the rate, none of those feeds permutes. -/
private theorem absorb_lanes_spec (s : shake256.Sponge) (data : Slice U8)
    (aligned : s.pos.val % 8 = 0) (whole : data.length % 8 = 0)
    (fits : s.pos.val + data.length < 136) :
    shake256.Sponge.absorb_loop0 s data 0#usize ⦃ out =>
      view out = (bytes data.val).foldl Spec.Keccak.feed (view s) ∧ out.pos.val < 136 ⦄ := by
  let target := (bytes data.val).foldl Spec.Keccak.feed (view s)
  unfold shake256.Sponge.absorb_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : shake256.Sponge × Usize) => data.length - p.2.val)
    (inv := fun p => p.2.val ≤ data.length ∧ p.2.val % 8 = 0 ∧
      p.1.pos.val = s.pos.val + p.2.val ∧
      ((bytes data.val).drop p.2.val).foldl Spec.Keccak.feed (view p.1) = target)
  · rintro ⟨state,k⟩ ⟨hk,align,pos,prior⟩
    simp only at hk align pos prior
    simp only [shake256.Sponge.absorb_loop0.body, step_simps]
    spec_split
    · have more : k.val < data.length := by scalar_tac
      have room : k.val + 8 ≤ data.length := by omega
      step as ⟨buf, restore, hbuf, hrestore⟩
      step as ⟨next, inc⟩
      rw [slice_get_range_some data k next (by scalar_tac) (by omega)]
      simp only [core.option.Option.expect, Result.ofOption, bind_ok]
      let chunk := data.val.slice k.val next.val
      have eight : chunk.length = 8 := by
        simp [chunk, List.slice, inc]
        simp only [Slice.length] at room
        omega
      have len : buf.length = (Slice.from chunk (by scalar_tac) : Slice U8).length := by
        simp [Slice.length, hbuf, Array.repeat_val, eight]
      let* ⟨written, hw⟩ ← core.slice.Slice.copy_from_slice.step_spec
      have input : (restore written).val = chunk := by
        rw [hrestore, Array.from_slice_val _ _ (by rw [hw]; simpa [chunk] using eight),
          hw, Slice.from_val]
      step as ⟨word, hword⟩
      change word.bv = (core.num.U64.from_le_bytes (restore written)).bv at hword
      rw [loaded, input] at hword
      step as ⟨lanes, back, hlanes, hback⟩
      step as ⟨idx, hidx⟩
      have bound : idx.val < 16 := by omega
      rw [slice_get_mut_usize_some lanes idx (by simp [Slice.length, hlanes]; omega)]
      simp only [core.option.Option.expect_mut, bind_ok]
      step as ⟨value, _, hval⟩
      step as ⟨p, hp⟩
      refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      have update : words (back (lanes.set_opt idx (some value))) =
          (words state.lanes).setIfInBounds idx.val
            ((words state.lanes)[idx.val]! ^^^ Spec.Keccak.laneBytes 0 (bytes chunk)) := by
        rw [words_eq_set state.lanes _ idx value
          (set_back state.lanes lanes back idx value hlanes hback)]
        simp only [hval, hword, hlanes, words_get state.lanes idx.val (by scalar_tac)]
      have feed := Spec.Keccak.feedWord (words state.lanes) idx.val (bytes chunk)
        (by simpa using eight) (by simp [words]; omega) (by omega)
      have start : 8 * idx.val = state.pos.val := by omega
      simp only [show ¬idx.val = 16 by omega, ↓reduceIte, start, ← update, ← hp] at feed
      have parts : (bytes data.val).drop k.val =
          bytes chunk ++ (bytes data.val).drop next.val := by
        unfold chunk
        rw [List.slice, bytes_take, bytes_drop, inc,
          Nat.add_sub_cancel_left, ← List.drop_drop]
        exact (List.take_append_drop _ _).symm
      rw [parts, List.foldl_append, view, feed] at prior
      exact prior
    · simp only [step_simps]
      have stop : k.val = data.length := by scalar_tac
      have empty : (bytes data.val).drop k.val = [] := List.drop_eq_nil_of_le (by simp [stop])
      simp only [empty, List.foldl_nil] at prior
      exact ⟨prior, by omega⟩
  · simp [target]

@[step] theorem absorb_spec (s : shake256.Sponge) (data : Slice U8) (hs : s.pos.val < 136) :
    shake256.Sponge.absorb s data ⦃ out =>
      view out = (bytes data.val).foldl Spec.Keccak.feed (view s) ∧ out.pos.val < 136 ⦄ := by
  unfold shake256.Sponge.absorb
  let* ⟨b, guard⟩ ← can_absorb_lanes_spec _ _ hs
  split
  · rename_i yes
    obtain ⟨pos, len, fits⟩ := guard yes
    exact absorb_lanes_spec _ _ pos (by simpa using len) (by simpa using fits)
  · simpa using absorb_loop_spec data s 0#usize (by simp) hs

private theorem put_prefix (out : Slice U8) (i : Usize) (x : U8) (hi : i.val < out.length) :
    bytes ((out.set i x).val.take (i.val+1)) =
    bytes (out.val.take i.val) ++ [x.bv] := by
  rw [Slice.set_val_eq, List.take_succ_eq_append_getElem (by simpa),
    List.take_set_of_le (le_refl i.val), List.getElem_set_self]
  simp

private def emits (a : Array U64 25#usize) (out : Slice U8) (pos i : Nat) : Spec.Bytes :=
  bytes (out.val.take i) ++ Spec.Keccak.squeeze (words a) pos (out.length - i)

private theorem emit_step (block a : Array U64 25#usize) (buf : Slice U8) (pos atPos idx : Usize)
    (byte : U8) (valid : idx.val < buf.length)
    (next : (words block, atPos.val) = (if pos.val = 136 then (Spec.Keccak.permute (words a), 0) else (words a, pos.val)))
    (byteEq : byte.bv = Spec.Keccak.extractByte (words block) atPos.val) :
    emits block (buf.set idx byte) (atPos.val+1) (idx.val+1) = emits a buf pos.val idx.val := by
  unfold emits
  rw [put_prefix _ _ _ valid]
  have count : buf.length - idx.val = (buf.length - (idx.val+1)) + 1 := by omega
  rw [count, Spec.Keccak.squeeze, ← next]
  simp [byteEq, Slice.length]

private theorem squeeze_loop_spec (initial : Array U64 25#usize) (out : Slice U8) :
    shake256.Sponge.finish_loop1 initial out 0#usize 0#usize ⦃ r =>
      bytes r.val = Spec.Keccak.squeeze (words initial) 0 out.length ⦄ := by
  let target := Spec.Keccak.squeeze (words initial) 0 out.length
  unfold shake256.Sponge.finish_loop1
  apply loop.spec_decr_nat
    (measure := fun (p : Array U64 25#usize × Slice U8 × Usize × Usize) => out.length - p.2.2.2.val)
    (inv := fun p => p.2.1.length = out.length ∧ p.2.2.2.val ≤ out.length ∧
      p.2.2.1.val ≤ 136 ∧ emits p.1 p.2.1 p.2.2.1.val p.2.2.2.val = target)
  · rintro ⟨a,buf,pos,idx⟩ ⟨len, bound, rate, acc⟩
    simp only at len bound rate acc
    simp only [shake256.Sponge.finish_loop1.body, step_simps]
    spec_split
    · have valid : idx.val < buf.length := by scalar_tac
      have run : (if pos = shake256.RATE then do
          let a' ← shake256.permute a
          ok (a', 0#usize) else ok (a,pos)) ⦃ pair =>
          pair.2.val < 136 ∧ (words pair.1, pair.2.val) =
            (if pos.val = 136 then (Spec.Keccak.permute (words a), 0) else (words a, pos.val)) ⦄ := by
        by_cases atEnd : pos = shake256.RATE
        · subst pos; simp only [↓reduceIte]; step*; simp [shake256.RATE, *]
        · have endNe : pos.val ≠ 136 := by
            intro he; apply atEnd; apply UScalar.eq_of_val_eq; simp [he, shake256.RATE]
          simp [atEnd, endNe]; omega
      let* ⟨block, atPos, fits, next⟩ ← run
      step*
      rw [slice_get_mut_usize_some buf idx valid]
      simp only [core.option.Option.expect_mut, bind_ok]
      step*
      refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have hb : b.bv = i6.bv.setWidth 8 := by
        rw [b_post]
        simp only [a2_post, List.getElem_map]
        rw [toLEBytes_getElem_zero]
      have ho : buf.set_opt idx (some b) = buf.set idx b :=
        Slice.ext _ _ (by rw [slice_set_opt_some_val, Slice.set_val_eq])
      rw [lane_of block s i2 (atPos.val / 8) s_post i2_post] at i3_post
      show emits block (buf.set_opt idx (some b)) pos2.val i7.val = _
      rw [ho, pos2_post, i7_post, ← acc]
      apply emit_step _ _ _ _ _ _ _ valid next
      simp only [Spec.Keccak.extractByte, words_at block (by scalar_tac : atPos.val / 8 < 25), hb,
        i6_post1, i3_post, i5_post, i4_post, Nat.mul_comm]
    · simp only [step_simps]
      have doneAt : idx.val = buf.length := by scalar_tac
      simpa [emits, doneAt, Spec.Keccak.squeeze, Slice.length, target] using acc
  · simp [emits, target]

private theorem can_squeeze_lanes_spec (len : Usize) :
    shake256.Sponge.can_squeeze_lanes len ⦃ b => b = true →
      len.val ≤ 136 ∧ len.val % 8 = 0 ⦄ := by
  unfold shake256.Sponge.can_squeeze_lanes
  simp only [shake256.RATE]
  step*

private theorem squeeze_lanes_spec (a : Array U64 25#usize) (out : Slice U8)
    (fit : out.length ≤ 136) (whole : out.length % 8 = 0) :
    shake256.Sponge.finish_loop0 a out 0#usize ⦃ r =>
      bytes r.val = Spec.Keccak.squeeze (words a) 0 out.length ⦄ := by
  unfold shake256.Sponge.finish_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : Slice U8 × Usize) => out.length - p.2.val)
    (inv := fun p => p.1.length = out.length ∧ p.2.val ≤ out.length ∧ p.2.val % 8 = 0 ∧
      bytes (p.1.val.take p.2.val) = Spec.Keccak.squeeze (words a) 0 p.2.val)
  · rintro ⟨buf, i⟩ ⟨len,hi,align,emitted⟩
    simp only at len hi align emitted
    simp only [shake256.Sponge.finish_loop0.body, step_simps]
    spec_split
    · have more : i.val < buf.length := by scalar_tac
      have room : i.val + 8 ≤ buf.length := by omega
      step as ⟨lanes, hlanes⟩
      step as ⟨idx, hidx⟩
      step as ⟨o, ho⟩
      step as ⟨word, hword⟩
      step as ⟨arr, harr⟩
      step as ⟨next, inc⟩
      step with slice_get_mut_range_spec buf i next (by scalar_tac) (by omega)
        as ⟨window, back, hwindow, hback⟩
      subst hwindow
      simp only [core.option.Option.expect_mut, bind_ok]
      step as ⟨src, hsrc⟩
      have copy : (Slice.from (buf.val.slice i.val next.val) (by scalar_tac)).length = src.length := by
        simp [Slice.length, List.slice, hsrc, inc]
        simp only [Slice.length] at room
        omega
      step with core.slice.Slice.copy_from_slice.step_spec as ⟨dest, hdest⟩
      have store := hback dest (by rw [hdest]; simp [Slice.length, hsrc, inc])
      rw [store]
      refine ⟨by simp [Slice.length, len], by omega, by omega, ?_, by omega⟩
      have eight : dest.val.length = 8 := by simp [hdest, hsrc]
      have endAt : next.val = i.val + dest.val.length := by omega
      have hread : word = a.val[i.val / 8]! := by
        rw [hword, lane_of a lanes idx _ hlanes hidx]
      rw [Slice.from_val, endAt, take_setSlice! _ _ _ (by scalar_tac),
        bytes_append, emitted, eight, squeeze_lane a _ align (by omega)]
      simp only [hdest, hsrc, Array.val_to_slice, harr, hread, core.num.U64.to_le_bytes, Array.from_val]
    · simp only [step_simps]
      have stop : i.val = out.length := by scalar_tac
      rw [stop, ← len, List.take_of_length_le (by simp [Slice.length])] at emitted
      exact emitted.trans (by rw [len])
  · simp [Spec.Keccak.squeeze]

private theorem squeeze_dispatch (a : Array U64 25#usize) (out : Slice U8) :
    (do
      let b ← shake256.Sponge.can_squeeze_lanes (Slice.len out)
      if b then shake256.Sponge.finish_loop0 a out 0#usize
      else shake256.Sponge.finish_loop1 a out 0#usize 0#usize) ⦃ r =>
        bytes r.val = Spec.Keccak.squeeze (words a) 0 out.length ⦄ := by
  let* ⟨b, guard⟩ ← can_squeeze_lanes_spec
  split
  · rename_i yes
    exact squeeze_lanes_spec _ _ (by simpa using (guard yes).1) (by simpa using (guard yes).2)
  · exact squeeze_loop_spec _ _

/-- Padding and squeezing for an arbitrary output length, including the
shared suffix/end-bit byte at rate position 135. -/
@[step] theorem finish_spec (sp : shake256.Sponge) (out : Slice U8) (hs : sp.pos.val < 136) :
    shake256.Sponge.finish sp out ⦃ r =>
      bytes r.val = Spec.Keccak.squeeze (Spec.Keccak.finalize (view sp)) 0 out.length ⦄ := by
  unfold shake256.Sponge.finish
  simp only [shake256.RATE]
  step*
  rw [slice_get_mut_usize_some s i2 (by simp [Slice.length, s_post]; scalar_tac)]
  simp only [core.option.Option.expect_mut, bind_ok]
  step*
  apply WP.spec_mono (squeeze_dispatch _ out)
  intro r hr
  rw [hr, a2_post, Spec.Keccak.finalize]
  congr 2
  have hs2 : (s.val[sp.pos.val / 8]'(by simp [s_post]; scalar_tac)) =
      sp.lanes.val[sp.pos.val / 8]'(by scalar_tac) := by
    simp only [s_post]
  have ha : words (to_slice_mut_back (s.set_opt i2 (some i4))) =
      Spec.Keccak.xorByte (words sp.lanes) sp.pos.val 31 := by
    rw [words_eq_set sp.lanes _ i2 i4
      (set_back sp.lanes s to_slice_mut_back i2 i4 s_post to_slice_mut_back_post),
      Spec.Keccak.xorByte]
    simp only [i2_post, i4_post1, hs2, pad_post1, i1_post, i_post]
    rw [words_get sp.lanes (sp.pos.val/8) (by scalar_tac), Nat.mul_comm]
    rfl
  have addr : i7.val = 16 := by scalar_tac
  rw [a1_post, words_set]
  unfold view
  simp only
  rw [← ha, Spec.Keccak.xorByte]
  simp only [addr, i9_post1, i8_post, i5_post1]
  rw [show (135 : Nat) / 8 = 16 from rfl,
    words_get (to_slice_mut_back (s.set_opt i2 (some i4))) 16 (by decide)]
  rfl

/-- The production SHAKE256 routine refines the byte-oriented FIPS 202
specification for every input slice and every output buffer size. -/
@[step] theorem shake256_spec (input out : Slice U8) :
    shake256.shake256 input out ⦃ r => bytes r.val = Spec.shake256 (bytes input.val) out.length ⦄ := by
  unfold shake256.shake256
  let* ⟨s, init, hs⟩ ← new_spec
  let* ⟨s', feed, hs'⟩ ← absorb_spec s input hs
  simpa only [Spec.shake256, feed, init] using finish_spec s' out hs'
#print axioms shake256_spec

end slhdsa.Keccak
