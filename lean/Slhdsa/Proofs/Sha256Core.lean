import Slhdsa.Proofs.Sha2Schedule
import Slhdsa.Proofs.Sha256Lanes
open Aeneas Aeneas.Std Result

/-! The Rust SHA-256 computes `Spec.sha256`. -/

namespace slhdsa
open Spec.SHA256

theorem be32_eq (a b c d : BitVec 8) :
    BitVec.setWidth 32 a <<< 24 ||| BitVec.setWidth 32 b <<< 16 ||| BitVec.setWidth 32 c <<< 8
      ||| BitVec.setWidth 32 d = a ++ b ++ c ++ d := by
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_eq_getElem?_getD]
  by_cases h1 : i < 8
  · simp [h1]; grind
  · by_cases h2 : i < 16
    · simp [h1, h2]; grind
    · by_cases h3 : i < 24
      · simp [h1, h2, h3]; grind
      · simp [h1, h2, h3]; grind

@[step]
theorem load_be32_spec (data : Slice U8) (off : Usize) (h : off.val + 3 < data.length) :
    sha256.load_be32 data off ⦃ r => r.bv = word (bytes data.val) off.val ⦄ := by
  unfold sha256.load_be32
  simp only [step_simps, lift, bind_ok, Array.to_slice_mut]
  let* ⟨ i, i_post ⟩ ← Usize.add_spec
  rw [slice_get_range_some data off i (by rw [UScalar.le_equiv]; omega) (by omega)]
  simp only [bind_ok, core.option.Option.expect, Result.ofOption]
  have hlen : (Array.repeat 4#usize 0#u8).to_slice.length =
      (Slice.from (data.val.slice off.val i.val) (by scalar_tac) : Slice U8).length := by
    simp [Slice.length, Array.repeat_val, List.slice, i_post]; simp only [Slice.length] at h; omega
  let* ⟨ s2, s2_post ⟩ ← core.slice.Slice.copy_from_slice.step_spec
  have a_post : (Array.from_slice (Array.repeat 4#usize 0#u8) s2).val = data.val.slice off.val (off.val + 4) := by
    rw [Array.from_slice_val _ _ (by rw [s2_post]; simpa using hlen.symm), s2_post, Slice.from_val, i_post]
  simp only [word]
  rw [u32_from_be_bytes_bv, a_post]
  rw [bytes_getElem! _ _ (by scalar_tac), bytes_getElem! _ _ (by scalar_tac),
    bytes_getElem! _ _ (by scalar_tac), bytes_getElem! _ _ (by scalar_tac)]
  have hl : off.val + 4 ≤ data.val.length := by simp only [Slice.length] at h; omega
  simp [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_drop,
    List.getElem?_eq_getElem (show off.val < data.val.length by omega),
    List.getElem?_eq_getElem (show off.val + 1 < data.val.length by omega),
    List.getElem?_eq_getElem (show off.val + 2 < data.val.length by omega),
    List.getElem?_eq_getElem (show off.val + 3 < data.val.length by omega)]

/-- The spec-level view of a list of machine words. -/
def wv (l : List U32) : List Word := l.map (·.bv)

@[simp] theorem wv_length (l : List U32) : (wv l).length = l.length := by simp [wv]

theorem wv_getElem! (l : List U32) (i : Nat) (h : i < l.length) :
    (wv l)[i]! = (l[i]'h).bv := by
  simp [wv, h]

@[simp] theorem rotr_bv (x : U32) (s : U32) :
    (core.num.U32.rotate_right x s).bv = x.bv.rotateRight s.val := rfl

theorem take_set_succ {α} (l : List α) (i : Nat) (x : α) (h : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h)]
  simp [List.take_set, List.set_eq_of_length_le]

theorem getElem!_take_drop {α} [Inhabited α] (l : List α) (off n k : Nat) (hk : k < n) :
    ((l.drop off).take n)[k]! = l[off + k]! := by
  simp [List.getElem?_drop, hk]

theorem K_eq : wv sha256.K.val = K := by
  unfold sha256.K
  rfl

theorem H0_eq : wv sha256.H0.val = H0 := by
  unfold sha256.H0
  rfl

/-- The spec-level view of the eight working variables. -/
def st8 (p : U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32) : State :=
  (p.1.bv, p.2.1.bv, p.2.2.1.bv, p.2.2.2.1.bv, p.2.2.2.2.1.bv, p.2.2.2.2.2.1.bv,
    p.2.2.2.2.2.2.1.bv, p.2.2.2.2.2.2.2.bv)

/-- Initial and final states use ordinary word order. -/
private def registers (v : Array U32 8#usize) : State :=
  ((v.val[0]!).bv, (v.val[1]!).bv, (v.val[2]!).bv, (v.val[3]!).bv,
   (v.val[4]!).bv, (v.val[5]!).bv, (v.val[6]!).bv, (v.val[7]!).bv)

open Sha256Lanes

variable {L : Usize}

/-- Each column represents one independent FIPS 180-4 execution. -/
private def column (v : Work L) (k : Nat) : State :=
  ((cell v 0 k).bv, (cell v 1 k).bv, (cell v 2 k).bv, (cell v 3 k).bv,
   (cell v 4 k).bv, (cell v 5 k).bv, (cell v 6 k).bv, (cell v 7 k).bv)

private def input (blocks : Blocks L) (k : Nat) := bytes (blocks.val[k]!).val

private def atRound (blocks : Blocks L) (init : State) (i k : Nat)
    (v : Work L) (w : Words L) : Prop :=
  column v k = (List.range i).foldl (round (schedule (input blocks k))) init ∧
  ∀ j < i, (cell w j k).bv = (schedule (input blocks k))[j]!

private def doneRounds (blocks : Blocks L) (init : State) (i : Nat)
    (v : Work L) (w : Words L) : Prop :=
  ∀ k < L.val, atRound blocks init i k v w

/-- Inside round i, just the columns to the left of lane have advanced. -/
private def progress (blocks : Blocks L) (init : State) (i lane : Nat)
    (v : Work L) (w : Words L) : Prop :=
  ∀ k < L.val, atRound blocks init (if k < lane then i + 1 else i) k v w

private theorem read_column (v : Work L) (lane : Usize) (hl : lane.val < L.val) :
    sha256.lanes.read v lane ⦃ out => registers out = column v lane.val ⦄ := by
  let* ⟨out, h⟩ ← read_spec v lane hl
  simp (disch := decide) only [registers, column, h]

private theorem round_values_spec (a : Array U32 8#usize) (B : Spec.Bytes)
    (i : Usize) (hi : i.val < 64) (word : U32) (hw : word.bv = (schedule B)[i.val]!) :
    sha256.round_values a (sha256.K.val[i.val]!) word ⦃ out =>
      registers out = round (schedule B) (registers a) i.val ⦄ := by
  have hk : K[i.val]! = (sha256.K.val[i.val]!).bv := by
    rw [← K_eq, wv_getElem!, getElem!_eq _ _ (by scalar_tac)]
  unfold sha256.round_values
  step*
  simp (disch := first | assumption | simp) [registers, round, bsig0, bsig1, Spec.SHA256.ch,
    Spec.SHA256.maj, sha2_choose, sha2_majority, getElem!_pos, *]

private theorem schedule_word_spec (x y first middle : U32) :
    sha256.schedule_word x y first middle ⦃ word =>
      word.bv = ssig1 y.bv + middle.bv + ssig0 x.bv + first.bv ⦄ := by
  unfold sha256.schedule_word
  step*
  simp [ssig0, ssig1, *]
  ac_rfl

private theorem advance (blocks : Blocks L) (init : State)
    (v : Work L) (w : Words L) (i lane : Usize) (word : U32)
    (hi : i.val < 64) (hl : lane.val < L.val)
    (inv : progress blocks init i.val lane.val v w)
    (hw : word.bv = (schedule (input blocks lane.val))[i.val]!) :
    sha256.lanes.step v lane (sha256.K.val[i.val]!) word ⦃ v' =>
      progress blocks init i.val (lane.val + 1) v'
        (w.set i ((w.val[i.val]!).set lane word)) ⦄ := by
  unfold sha256.lanes.step
  let* ⟨a, ha⟩ ← read_column v lane hl
  let* ⟨next, hn⟩ ← round_values_spec a _ i hi word hw
  let* ⟨v', h⟩ ← write_spec v lane next hl
  intro k hk
  have prev := inv k hk
  by_cases eq : k = lane.val
  · subst k
    simp only [lt_self_iff_false, ite_false] at prev
    simp only [Nat.lt_succ_self, ite_true]
    constructor
    · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ← prev.1, ← ha, ← hn]
      simp (disch := decide) only [column, registers, h, ite_true]
    · intro j hj
      rw [cell_set _ _ _ _ hi hl]
      by_cases eq : j = i.val
      · subst j; simpa using hw
      · simp only [eq, false_and, ite_false]
        exact prev.2 j (by omega)
  · simp only [show k < lane.val + 1 ↔ k < lane.val by omega]
    constructor
    · rw [← prev.1]
      simp (disch := decide) only [column, h, eq, ite_false]
    · intro j hj
      rw [cell_set _ _ _ _ hi hl]
      simp only [eq, and_false, ite_false]
      exact prev.2 j hj

private theorem complete (blocks : Blocks L) (init : State) (i lane : Nat)
    (v : Work L) (w : Words L) (h : L.val ≤ lane) (inv : progress blocks init i lane v w) :
    doneRounds blocks init (i + 1) v w := by
  intro k hk
  simpa only [show k < lane by omega, ite_true] using inv k hk

private theorem input_round_spec (blocks : Blocks L) (init : State)
    (v : Work L) (w : Words L) (i : Usize) (hi : i.val < 16)
    (inv : doneRounds blocks init i.val v w) :
    sha256.lanes.input_round v w blocks i ⦃ r =>
      doneRounds blocks init (i.val + 1) r.1 r.2 ⦄ := by
  have lt : i.val < 64 := by omega
  simp only [sha256.lanes.input_round, lift, bind_ok, get_array sha256.K i lt,
    core.option.Option.expect, Result.ofOption, sha256.lanes.input_round_loop]
  apply loop.spec_decr_nat
    (measure := fun (p : Work L × Words L × Usize) => L.val - p.2.2.val)
    (inv := fun p => progress blocks init i.val p.2.2.val p.1 p.2.1)
  · rintro ⟨work, ws, lane⟩ prev
    simp only at prev
    simp only [sha256.lanes.input_round_loop.body]
    split
    · have hl : lane.val < L.val := by scalar_tac
      simp only [step_simps, lift, bind_ok, get_array blocks lane hl, Array.to_slice_mut,
        get_array_mut ws i lt, get_array_mut _ lane hl, core.option.Option.expect,
        Result.ofOption, core_option_expect_mut_some, array_from_slice_set_opt]
      step as ⟨offset, ho⟩
      step as ⟨word, hw⟩
      have read : word.bv = (schedule (input blocks lane.val))[i.val]! := by
        rw [schedule_lt16 _ _ hi, hw, ho, Nat.mul_comm, Array.val_to_slice]
        rfl
      let* ⟨v', next⟩ ← advance blocks init work ws i lane word lt hl prev read
      step as ⟨lane1, inc⟩
      exact ⟨by rwa [inc], by omega⟩
    · simp only [WP.spec_ok]
      exact complete _ _ _ _ _ _ (by scalar_tac) prev
  · simpa [progress, doneRounds] using inv

/-- Schedule inputs are snapshots of earlier rows, never the row being updated. -/
private theorem schedule_loop_spec (blocks : Blocks L) (init : State)
    (v : Work L) (w : Words L) (i : Usize) (lo : 16 ≤ i.val) (hi : i.val < 64)
    (inv : doneRounds blocks init i.val v w) :
    sha256.lanes.schedule_round_loop v w i (sha256.K.val[i.val]!)
        (w.val[i.val - 15]!) (w.val[i.val - 2]!) (w.val[i.val - 16]!) (w.val[i.val - 7]!)
        0#usize ⦃ r => doneRounds blocks init (i.val + 1) r.1 r.2 ⦄ := by
  unfold sha256.lanes.schedule_round_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Work L × Words L × Usize) => L.val - p.2.2.val)
    (inv := fun p => progress blocks init i.val p.2.2.val p.1 p.2.1)
  · rintro ⟨work, ws, lane⟩ prev
    simp only at prev
    simp only [sha256.lanes.schedule_round_loop.body]
    split
    · have hl : lane.val < L.val := by scalar_tac
      simp only [step_simps, lift, bind_ok, get_array _ lane hl, Array.to_slice_mut,
        get_array_mut ws i hi, get_array_mut _ lane hl, core.option.Option.expect,
        Result.ofOption, core_option_expect_mut_some, array_from_slice_set_opt]
      let* ⟨word, hw⟩ ← schedule_word_spec _ _ _ _
      have read : word.bv = (schedule (input blocks lane.val))[i.val]! := by
        have words := (inv lane.val hl).2
        rw [schedule_rec _ _ lo hi, ← words _ (by omega), ← words _ (by omega),
          ← words _ (by omega), ← words _ (by omega)]
        exact hw
      let* ⟨v', next⟩ ← advance blocks init work ws i lane word hi hl prev read
      step as ⟨lane1, inc⟩
      exact ⟨by rwa [inc], by omega⟩
    · simp only [WP.spec_ok]
      exact complete _ _ _ _ _ _ (by scalar_tac) prev
  · simpa [progress, doneRounds] using inv

private theorem schedule_round_spec (blocks : Blocks L) (init : State)
    (v : Work L) (w : Words L) (i : Usize) (lo : 16 ≤ i.val) (hi : i.val < 64)
    (inv : doneRounds blocks init i.val v w) :
    sha256.lanes.schedule_round v w i ⦃ r =>
      doneRounds blocks init (i.val + 1) r.1 r.2 ⦄ := by
  simp only [sha256.lanes.schedule_round, lift, bind_ok, get_array sha256.K i hi,
    core.option.Option.expect, Result.ofOption]
  step as ⟨a, ha⟩
  simp only [get_array w a (by simp; omega), bind_ok]
  step as ⟨b, hb⟩
  simp only [get_array w b (by simp; omega), bind_ok]
  step as ⟨c, hc⟩
  simp only [get_array w c (by simp; omega), bind_ok]
  step as ⟨d, hd⟩
  simp only [get_array w d (by simp; omega), bind_ok,
    ha, hb, hc, hd]
  exact schedule_loop_spec blocks init v w i lo hi inv

private theorem first_rounds_spec (blocks : Blocks L) (init : State)
    (w : Words L) (v : Work L) (start : ∀ k < L.val, column v k = init) :
    sha256.lanes.compress_loop0 blocks w v 0#usize ⦃ r =>
      r.2.2.val = 16 ∧ doneRounds blocks init 16 r.2.1 r.1 ⦄ := by
  unfold sha256.lanes.compress_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : Words L × Work L × Usize) => 16 - p.2.2.val)
    (inv := fun p => p.2.2.val ≤ 16 ∧ doneRounds blocks init p.2.2.val p.2.1 p.1)
  · rintro ⟨ws, work, i⟩ ⟨hi, inv⟩
    simp only at hi inv
    simp only [sha256.lanes.compress_loop0.body]
    split
    · have lt : i.val < 16 := by scalar_tac
      let* ⟨v1, w1, next⟩ ← input_round_spec blocks init work ws i lt inv
      step as ⟨i1, inc⟩
      exact ⟨by omega, by rwa [inc], by omega⟩
    · simp only [WP.spec_ok]
      have eq : i.val = 16 := by scalar_tac
      exact ⟨eq, by rwa [← eq]⟩
  · simpa [doneRounds, atRound] using start

private theorem remaining_rounds_spec (blocks : Blocks L) (init : State)
    (w : Words L) (v : Work L) (i : Usize)
    (start : i.val = 16) (inv : doneRounds blocks init 16 v w) :
    sha256.lanes.compress_loop1 w v i ⦃ r => ∀ k < L.val,
      column r k = (List.range 64).foldl (round (schedule (input blocks k))) init ⦄ := by
  unfold sha256.lanes.compress_loop1
  apply loop.spec_decr_nat
    (measure := fun (p : Words L × Work L × Usize) => 64 - p.2.2.val)
    (inv := fun p => 16 ≤ p.2.2.val ∧ p.2.2.val ≤ 64 ∧ p.2.2.val % 4 = 0 ∧
      doneRounds blocks init p.2.2.val p.2.1 p.1)
  · rintro ⟨w, v, i⟩ ⟨lo, hi, aligned, inv⟩
    simp only at lo hi aligned inv
    simp only [sha256.lanes.compress_loop1.body]
    split
    · have lt : i.val < 64 := by scalar_tac
      have next (k : Nat) (hk : k < 4) (j : Usize) (hj : j.val = i.val + k)
          (x : Work L) (ws : Words L) (prev : doneRounds blocks init (i.val + k) x ws) :
          sha256.lanes.schedule_round x ws j ⦃ r =>
            doneRounds blocks init (i.val + (k + 1)) r.1 r.2 ⦄ := by
        rw [← Nat.add_assoc, ← hj]
        exact schedule_round_spec blocks init _ _ _ (by omega) (by omega) (by rwa [hj])
      let* ⟨v1, w1, h1⟩ ← next 0 (by decide) i rfl v w inv
      step as ⟨i1, e1⟩
      let* ⟨v2, w2, h2⟩ ← next 1 (by decide) i1 e1 v1 w1 h1
      step as ⟨i2, e2⟩
      let* ⟨v3, w3, h3⟩ ← next 2 (by decide) i2 e2 v2 w2 h2
      step as ⟨i3, e3⟩
      let* ⟨v4, w4, h4⟩ ← next 3 (by decide) i3 e3 v3 w3 h3
      step as ⟨i4, e4⟩
      exact ⟨by omega, by omega, by omega, by rwa [e4], by omega⟩
    · simp only [WP.spec_ok]
      have eq : i.val = 64 := by scalar_tac
      rw [← eq]
      exact fun k hk => (inv k hk).1
  · simp [start, inv]

private theorem finish_spec (state : Array U32 8#usize) (blocks : Blocks L)
    (v : Work L) (out : Array (Array U32 8#usize) L)
    (result : ∀ k < L.val, column v k =
      (List.range 64).foldl (round (schedule (input blocks k))) (registers state)) :
    sha256.lanes.compress_loop2 state v out 0#usize ⦃ r => ∀ k < L.val,
      wv (r.val[k]!).val = compress (wv state.val) (input blocks k) ⦄ := by
  unfold sha256.lanes.compress_loop2
  apply loop.spec_decr_nat
    (measure := fun (p : Array (Array U32 8#usize) L × Usize) => L.val - p.2.val)
    (inv := fun p => ∀ k < p.2.val,
      wv (p.1.val[k]!).val = compress (wv state.val) (input blocks k))
  · rintro ⟨out, lane⟩ inv
    simp only at inv
    simp only [sha256.lanes.compress_loop2.body]
    split
    · have hl : lane.val < L.val := by scalar_tac
      let* ⟨work, read⟩ ← read_column v lane hl
      simp only [step_simps, lift, bind_ok, Array.to_slice_mut, get_array_mut out lane hl,
        core_option_expect_mut_some, array_from_slice_set_opt]
      step*
      refine ⟨?_, by omega⟩
      intro k hk
      rw [get_set _ _ _ hl]
      split
      · subst k
        have regs : registers state = ((wv state.val)[0]!, (wv state.val)[1]!,
            (wv state.val)[2]!, (wv state.val)[3]!, (wv state.val)[4]!,
            (wv state.val)[5]!, (wv state.val)[6]!, (wv state.val)[7]!) := by
          simp (disch := simp) [registers, wv, getElem!_pos]
        rw [Spec.SHA256.compress, ← regs, ← result _ hl, ← read]
        simp (disch := simp) [wv, registers, getElem!_pos, *]
      · exact inv k (by omega)
    · simp only [WP.spec_ok]
      exact fun k hk => inv k (by scalar_tac)
  · simp

/-- One SHA-256 compression per column. The proof covers any width, including
the single-block entry point and the eight independent chains. -/
theorem compress_lanes_spec (state : Array U32 8#usize) (blocks : Blocks L) :
    sha256.lanes.compress state blocks ⦃ r => ∀ k < L.val,
      wv (r.val[k]!).val = compress (wv state.val) (bytes (blocks.val[k]!).val) ⦄ := by
  unfold sha256.lanes.compress
  step*
  let initial : Work L := Array.make 8#usize [
    Array.repeat L i, Array.repeat L i1, Array.repeat L i2, Array.repeat L i3,
    Array.repeat L i4, Array.repeat L i5, Array.repeat L i6, Array.repeat L i7]
  have columns : ∀ k < L.val, column initial k = registers state := by
    intro k hk
    simp (disch := first | assumption | simp)
      [column, cell, initial, registers, Array.repeat_val, getElem!_pos, *]
  let* ⟨w, v, i, start, inv⟩ ← first_rounds_spec blocks (registers state) _ initial columns
  let* ⟨v1, result⟩ ← remaining_rounds_spec blocks _ w v i start inv
  exact finish_spec state blocks v1 _ result

@[step]
theorem compress_portable_spec (state : Array U32 8#usize) (data : Slice U8) (off : Usize)
    (hoff : off.val + 64 ≤ data.length) :
    sha256.compress_portable state data off ⦃ r =>
      wv r.val = compress (wv state.val) (((bytes data.val).drop off.val).take 64) ⦄ := by
  unfold sha256.compress_portable
  step as ⟨stop, endAt⟩
  rw [slice_get_range_some data off stop (by scalar_tac) (by omega)]
  simp only [core.option.Option.expect, Result.ofOption, bind_ok]
  let block := Slice.from (data.val.slice off.val stop.val) (by scalar_tac)
  have len : block.length = 64 := by
    simp [block, Slice.length, List.slice, endAt]
    simp only [Slice.length] at hoff
    omega
  have sliced : bytes block.val = ((bytes data.val).drop off.val).take 64 := by
    simp [block, List.slice, endAt]
  step*
  let* ⟨out, result⟩ ← compress_lanes_spec state (index_mut_back (to_slice_mut_back s1))
  step as ⟨r, hr⟩
  have one := result 0 (by simp)
  have field : (to_slice_mut_back s1).val = block.val := by
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by rw [s1_post]; exact len),
      s1_post]
  rw [index_mut_back_post, get_set _ _ _ (by simp), ite_eq_left (show 0 = (0#usize).val by simp), field, sliced] at one
  rw [hr, ← getElem!_eq out.val 0 (by simp)]
  exact one

end slhdsa
