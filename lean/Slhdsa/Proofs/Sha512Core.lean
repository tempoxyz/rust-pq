import Slhdsa.Proofs.Sha256
open Aeneas Aeneas.Std Result

/-! SHA-512: the schedule, the portable compression function and the padding loops.

The rest of SHA-512 and HMAC-SHA-512 is in `Sha512.lean`, which goes through
`sha512::compress` (`Compress512Top.lean`, the one SHA-512 proof file that
depends on the build). -/

namespace slhdsa

/-! The helper lemmas live in `slhdsa.S512`, so that their names do not clash with the
SHA-256 analogues in `slhdsa`. -/
namespace S512
open Spec.SHA512

/-- Appending a slice of bytes to a vector. -/
@[local step]
theorem extend_u8_spec (v : alloc.vec.Vec U8) (s : Slice U8)
    (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ :=
  extend_from_slice_u8_spec v s h

set_option maxHeartbeats 4000000 in
theorem be64_eq (a b c d e f g h : BitVec 8) :
    BitVec.setWidth 64 a <<< 56 ||| BitVec.setWidth 64 b <<< 48 ||| BitVec.setWidth 64 c <<< 40
      ||| BitVec.setWidth 64 d <<< 32 ||| BitVec.setWidth 64 e <<< 24
      ||| BitVec.setWidth 64 f <<< 16 ||| BitVec.setWidth 64 g <<< 8
      ||| BitVec.setWidth 64 h = a ++ b ++ c ++ d ++ e ++ f ++ g ++ h := by
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_eq_getElem?_getD]
  by_cases h1 : i < 8
  · simp [h1]; grind
  · by_cases h2 : i < 16
    · simp [h1, h2]; grind
    · by_cases h3 : i < 24
      · simp [h1, h2, h3]; grind
      · by_cases h4 : i < 32
        · simp [h1, h2, h3, h4]; grind
        · by_cases h5 : i < 40
          · simp [h1, h2, h3, h4, h5]; grind
          · by_cases h6 : i < 48
            · simp [h1, h2, h3, h4, h5, h6]; grind
            · by_cases h7 : i < 56
              · simp [h1, h2, h3, h4, h5, h6, h7]; grind
              · simp [h1, h2, h3, h4, h5, h6, h7]; grind

set_option maxHeartbeats 4000000 in
@[step]
theorem load_be64_spec (data : Slice U8) (off : Usize) (h : off.val + 7 < data.length) :
    sha512.load_be64 data off ⦃ r => r.bv = word (bytes data.val) off.val ⦄ := by
  unfold sha512.load_be64
  simp only [lift, bind_ok, Array.to_slice_mut]
  let* ⟨ i, i_post ⟩ ← Usize.add_spec
  rw [slice_get_range_some data off i (by rw [UScalar.le_equiv]; omega) (by omega)]
  simp only [bind_ok, core.option.Option.expect, Result.ofOption]
  have hlen : (Array.repeat 8#usize 0#u8).to_slice.length =
      (Slice.from (data.val.slice off.val i.val) (by scalar_tac) : Slice U8).length := by
    simp [Slice.length, Array.repeat_val, List.slice, i_post]; simp only [Slice.length] at h; omega
  let* ⟨ s2, s2_post ⟩ ← core.slice.Slice.copy_from_slice.step_spec
  have a_post : (Array.from_slice (Array.repeat 8#usize 0#u8) s2).val = data.val.slice off.val (off.val + 8) := by
    rw [Array.from_slice_val _ _ (by rw [s2_post]; simpa using hlen.symm), s2_post, Slice.from_val, i_post]
  simp only [word]
  rw [u64_from_be_bytes_bv, a_post]
  rw [bytes_getElem! _ _ (by scalar_tac), bytes_getElem! _ _ (by scalar_tac),
    bytes_getElem! _ _ (by scalar_tac), bytes_getElem! _ _ (by scalar_tac),
    bytes_getElem! _ _ (by scalar_tac), bytes_getElem! _ _ (by scalar_tac),
    bytes_getElem! _ _ (by scalar_tac), bytes_getElem! _ _ (by scalar_tac)]
  have hl : off.val + 8 ≤ data.val.length := by simp only [Slice.length] at h; omega
  simp [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
    List.getElem?_eq_getElem (show off.val < data.val.length by omega),
    List.getElem?_eq_getElem (show off.val + 1 < data.val.length by omega),
    List.getElem?_eq_getElem (show off.val + 2 < data.val.length by omega),
    List.getElem?_eq_getElem (show off.val + 3 < data.val.length by omega),
    List.getElem?_eq_getElem (show off.val + 4 < data.val.length by omega),
    List.getElem?_eq_getElem (show off.val + 5 < data.val.length by omega),
    List.getElem?_eq_getElem (show off.val + 6 < data.val.length by omega),
    List.getElem?_eq_getElem (show off.val + 7 < data.val.length by omega)]

/-- The spec-level view of a list of machine words. -/
def wv (l : List U64) : List Word := l.map (·.bv)

@[simp] theorem wv_length (l : List U64) : (wv l).length = l.length := by simp [wv]

theorem wv_getElem! (l : List U64) (i : Nat) (h : i < l.length) :
    (wv l)[i]! = (l[i]'h).bv := by
  simp [wv, h]

@[simp] theorem rotr_bv (x : U64) (s : U32) :
    (core.num.U64.rotate_right x s).bv = x.bv.rotateRight s.val := rfl

theorem K_eq : wv sha512.K.val = K := by
  unfold sha512.K
  rfl

theorem H0_eq : wv sha512.H0.val = H0 := by
  unfold sha512.H0
  rfl

/-- The spec-level view of the eight working variables. -/
def st8 (p : U64 × U64 × U64 × U64 × U64 × U64 × U64 × U64) : State :=
  (p.1.bv, p.2.1.bv, p.2.2.1.bv, p.2.2.2.1.bv, p.2.2.2.2.1.bv, p.2.2.2.2.2.1.bv,
    p.2.2.2.2.2.2.1.bv, p.2.2.2.2.2.2.2.bv)

/-- The two loops share an invariant: the first i schedule words are
available, and the working state already accounts for exactly those rounds. -/
private def registers (v : Array U64 8#usize) : State :=
  ((v.val[0]!).bv, (v.val[1]!).bv, (v.val[2]!).bv, (v.val[3]!).bv,
   (v.val[4]!).bv, (v.val[5]!).bv, (v.val[6]!).bv, (v.val[7]!).bv)

private def doneRounds (B : Spec.Bytes) (init : State) (i : Nat)
    (v : Array U64 8#usize) (w : Array U64 80#usize) : Prop :=
  registers v = (List.range i).foldl (round (schedule B)) init ∧
  ∀ j < i, (w.val[j]!).bv = (schedule B)[j]!

private theorem round_spec (B : Spec.Bytes) (init : State)
    (v : Array U64 8#usize) (w : Array U64 80#usize) (i : Usize) (word : U64)
    (hi : i.val < 80) (inv : doneRounds B init i.val v w)
    (hw : word.bv = (schedule B)[i.val]!) :
    sha512.round v w i word ⦃ r => doneRounds B init (i.val + 1) r.1 r.2 ⦄ := by
  unfold sha512.round
  step*
  rw [slice_get_mut_usize_some s i (by simp [Slice.length, s_post]; omega)]
  simp only [core.option.Option.expect_mut, bind_ok]
  step*
  constructor
  · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← inv.1]
    have hk : K[i.val]! = (sha512.K.val[i.val]'(by scalar_tac)).bv := by
      rw [← K_eq, wv_getElem!]
    simp (disch := simp) [registers, round, bsig0, bsig1, Spec.SHA512.ch, Spec.SHA512.maj,
      sha2_choose, sha2_majority, getElem!_pos, *]
  · have hv : (to_slice_mut_back (s.set_opt i (some word))).val = w.val.set i.val word := by
      rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by simp [s_post]),
        slice_set_opt_some_val, s_post]
    intro j hj
    simp only [hv]
    by_cases eq : j = i.val
    · subst j; simpa [List.getElem?_set, hi] using hw
    · have keep : (w.val.set i.val word)[j]! = w.val[j]! := by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm eq)]
      rw [keep]
      exact inv.2 j (by omega)

private theorem schedule_round_spec (B : Spec.Bytes) (init : State)
    (v : Array U64 8#usize) (w : Array U64 80#usize) (i : Usize)
    (lo : 16 ≤ i.val) (hi : i.val < 80) (inv : doneRounds B init i.val v w) :
    sha512.schedule_round v w i ⦃ r => doneRounds B init (i.val + 1) r.1 r.2 ⦄ := by
  unfold sha512.schedule_round
  step*
  apply round_spec _ _ _ _ _ _ hi inv
  have read : ∀ j (hj : j < i.val), (schedule B)[j]! = (w.val[j]'(by simp; omega)).bv := by
    intro j hj
    rw [← inv.2 _ hj, getElem!_eq _ _ (by simp; omega)]
  rw [H512.schedule_rec _ _ lo hi, read _ (by omega), read _ (by omega),
    read _ (by omega), read _ (by omega)]
  simp [ssig0, ssig1, *]
  ac_rfl

private theorem first_rounds_spec (block : Slice U8) (w : Array U64 80#usize)
    (v : Array U64 8#usize) (size : block.length = 128) :
    sha512.compress_portable_loop0 block w v 0#usize ⦃ r =>
      r.2.2.val = 16 ∧ doneRounds (bytes block.val) (registers v) 16 r.2.1 r.1 ⦄ := by
  unfold sha512.compress_portable_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : Array U64 80#usize × Array U64 8#usize × Usize) => 16 - p.2.2.val)
    (inv := fun p => p.2.2.val ≤ 16 ∧
      doneRounds (bytes block.val) (registers v) p.2.2.val p.2.1 p.1)
  · rintro ⟨ws, work, i⟩ ⟨hi, inv⟩
    simp only at hi inv
    simp only [sha512.compress_portable_loop0.body]
    split
    · rename_i more
      have lt : i.val < 16 := by scalar_tac
      step as ⟨j, offset⟩
      step as ⟨word, input⟩
      have read : word.bv = (schedule (bytes block.val))[i.val]! := by
        rw [H512.schedule_lt16 _ _ lt, input, offset, Nat.mul_comm]
      let* ⟨v1, w1, next⟩ ← round_spec _ _ work ws i word (by omega) inv read
      step as ⟨i1, inc⟩
      exact ⟨by omega, by rwa [inc], by omega⟩
    · simp only [WP.spec_ok]
      have eq : i.val = 16 := by scalar_tac
      exact ⟨eq, by rwa [← eq]⟩
  · simp [doneRounds]

private theorem remaining_rounds_spec (B : Spec.Bytes) (init : State)
    (w : Array U64 80#usize) (v : Array U64 8#usize) (i : Usize)
    (start : i.val = 16) (inv : doneRounds B init 16 v w) :
    sha512.compress_portable_loop1 w v i ⦃ r =>
      registers r = (List.range 80).foldl (round (schedule B)) init ⦄ := by
  unfold sha512.compress_portable_loop1
  apply loop.spec_decr_nat
    (measure := fun (p : Array U64 80#usize × Array U64 8#usize × Usize) => 80 - p.2.2.val)
    (inv := fun p => 16 ≤ p.2.2.val ∧ p.2.2.val ≤ 80 ∧ p.2.2.val % 8 = 0 ∧
      doneRounds B init p.2.2.val p.2.1 p.1)
  · rintro ⟨w, v, i⟩ ⟨lo, hi, aligned, inv⟩
    simp only at lo hi aligned inv
    simp only [sha512.compress_portable_loop1.body]
    split
    · rename_i more
      have lt : i.val < 80 := by scalar_tac
      have next (k : Nat) (hk : k < 8) (j : Usize) (hj : j.val = i.val + k)
          (x : Array U64 8#usize) (ws : Array U64 80#usize)
          (prev : doneRounds B init (i.val + k) x ws) :
          sha512.schedule_round x ws j ⦃ r => doneRounds B init (i.val + (k + 1)) r.1 r.2 ⦄ := by
        rw [← Nat.add_assoc, ← hj]
        exact schedule_round_spec B init _ _ _ (by omega) (by omega) (by rwa [hj])
      let* ⟨v1, w1, h1⟩ ← next 0 (by decide) i rfl v w inv
      step as ⟨i1, e1⟩
      let* ⟨v2, w2, h2⟩ ← next 1 (by decide) i1 e1 v1 w1 h1
      step as ⟨i2, e2⟩
      let* ⟨v3, w3, h3⟩ ← next 2 (by decide) i2 e2 v2 w2 h2
      step as ⟨i3, e3⟩
      let* ⟨v4, w4, h4⟩ ← next 3 (by decide) i3 e3 v3 w3 h3
      step as ⟨i4, e4⟩
      let* ⟨v5, w5, h5⟩ ← next 4 (by decide) i4 e4 v4 w4 h4
      step as ⟨i5, e5⟩
      let* ⟨v6, w6, h6⟩ ← next 5 (by decide) i5 e5 v5 w5 h5
      step as ⟨i6, e6⟩
      let* ⟨v7, w7, h7⟩ ← next 6 (by decide) i6 e6 v6 w6 h6
      step as ⟨i7, e7⟩
      let* ⟨v8, w8, h8⟩ ← next 7 (by decide) i7 e7 v7 w7 h7
      step as ⟨i8, e8⟩
      exact ⟨by omega, by omega, by omega, by rwa [e8], by omega⟩
    · simp only [WP.spec_ok]
      have eq : i.val = 80 := by scalar_tac
      rw [← eq]
      exact inv.1
  · simp [start, inv]

@[step]
theorem compress_portable_spec (state : Array U64 8#usize) (data : Slice U8) (off : Usize)
    (hoff : off.val + 128 ≤ data.length) :
    sha512.compress_portable state data off ⦃ r =>
      wv r.val = compress (wv state.val) (((bytes data.val).drop off.val).take 128) ⦄ := by
  unfold sha512.compress_portable
  step as ⟨stop, endAt⟩
  rw [slice_get_range_some data off stop (by scalar_tac) (by omega)]
  simp only [core.option.Option.expect, Result.ofOption, bind_ok]
  let block := Slice.from (data.val.slice off.val stop.val) (by scalar_tac)
  have len : block.length = 128 := by
    simp [block, Slice.length, List.slice, endAt]
    simp only [Slice.length] at hoff
    omega
  let* ⟨w, v, i, start, inv⟩ ← first_rounds_spec block _ state len
  let* ⟨out, result⟩ ← remaining_rounds_spec _ _ w v i start inv
  step*
  have sliced : bytes block.val = ((bytes data.val).drop off.val).take 128 := by
    simp [block, List.slice, endAt]
  simp only [Spec.SHA512.compress, ← sliced]
  have regs : registers state = ((wv state.val)[0]!, (wv state.val)[1]!, (wv state.val)[2]!,
      (wv state.val)[3]!, (wv state.val)[4]!, (wv state.val)[5]!, (wv state.val)[6]!, (wv state.val)[7]!) := by
    simp (disch := simp) [registers, wv, getElem!_pos]
  rw [← regs, ← result]
  simp (disch := simp) [wv, registers, getElem!_pos, *]

theorem pad_loop_spec (p0 : alloc.vec.Vec U8) (hlen : p0.length + 128 ≤ Usize.max) :
    sha512.pad_loop p0 ⦃ r =>
      r.val = p0.val ++ List.replicate ((240 - p0.length % 128) % 128) 0#u8 ⦄ := by
  unfold sha512.pad_loop
  apply loop.spec_decr_nat
    (measure := fun (p : alloc.vec.Vec U8) =>
      p0.length + (240 - p0.length % 128) % 128 - p.length)
    (inv := fun p => ∃ j, j ≤ (240 - p0.length % 128) % 128 ∧
      p.val = p0.val ++ List.replicate j 0#u8)
  · rintro p ⟨j, hj, hp⟩
    simp only [sha512.pad_loop.body]
    have hl : p.length = p0.length + j := by
      simp only [alloc.vec.Vec.length, hp, List.length_append, List.length_replicate]
    step*
    · rename_i hne
      have hne' : (p0.length + j) % 128 ≠ 112 := by
        rw [← hl]; simp at hne; scalar_tac
      have hlt : j < (240 - p0.length % 128) % 128 := by omega
      refine ⟨⟨j + 1, by omega, ?_⟩, ?_⟩
      · rw [p1_post, hp, List.replicate_succ']; simp
      · have : p1.length = p.length + 1 := by simp [alloc.vec.Vec.length, p1_post]
        omega
  · exact ⟨0, by omega, by simp⟩


end S512

end slhdsa
