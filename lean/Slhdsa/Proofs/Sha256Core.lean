import Slhdsa.Proofs.SafeOps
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
  simp only [lift, bind_ok, Array.to_slice_mut]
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
  simp [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
    List.getElem?_eq_getElem (show off.val < data.val.length by omega),
    List.getElem?_eq_getElem (show off.val + 1 < data.val.length by omega),
    List.getElem?_eq_getElem (show off.val + 2 < data.val.length by omega),
    List.getElem?_eq_getElem (show off.val + 3 < data.val.length by omega)]


theorem load_block_loop_spec (block : Slice U8) (w : Array U32 64#usize) (i : Usize)
    (hb : 64 ≤ block.length) (hi : i.val ≤ 16)
    (hinv : ∀ j < i.val, (w.val[j]!).bv = word (bytes block.val) (4 * j)) :
    sha256.load_block_loop block w i ⦃ r =>
      ∀ j < 16, (r.val[j]!).bv = word (bytes block.val) (4 * j) ⦄ := by
  unfold sha256.load_block_loop
  apply loop.spec_decr_nat (measure := fun (p : Array U32 64#usize × Usize) => 16 - p.2.val)
    (inv := fun p => p.2.val ≤ 16 ∧
      ∀ j < p.2.val, (p.1.val[j]!).bv = word (bytes block.val) (4 * j))
  · rintro ⟨w, i⟩ ⟨hi, hinv⟩
    simp only [sha256.load_block_loop.body]
    simp only at hi hinv
    split
    · rename_i hlt
      have hi16 : i.val < 16 := by scalar_tac
      have hil : i.val < w.val.length := by simp; omega
      step*
      rw [slice_get_mut_usize_some s i (by simp [Slice.length, s_post]; omega)]
      simp only [core.option.Option.expect_mut, bind_ok]
      step*
      have hv : (to_slice_mut_back (s.set_opt i (some word))).val = w.val.set i.val word := by
        rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by simp [s_post]), slice_set_opt_some_val, s_post]
      refine ⟨by omega, ?_, by omega⟩
      intro j hj
      rw [hv]
      by_cases hji : j = i.val
      · subst hji
        have h64 : i.val < 64 := by omega
        have hset : (w.val.set i.val word)[i.val]! = word := by simp [List.getElem?_set, h64]
        rw [hset, word_post, i1_post, Nat.mul_comm]
      · have hj' : j < i.val := by omega
        have hset : (w.val.set i.val word)[j]! = w.val[j]! := by
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_set, show i.val ≠ j by omega]
        rw [hset]
        exact hinv j hj'
    · simp only [WP.spec_ok]
      have : i.val = 16 := by scalar_tac
      rw [← this]; exact hinv
  · exact ⟨hi, hinv⟩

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

theorem repeat_succ {α} (f : α → α) (n : Nat) (a : α) :
    Nat.repeat f (n + 1) a = f (Nat.repeat f n a) := rfl

/-! Equivalent forms of the SHA-256 bit functions, with fewer register copies on x86. -/

theorem rotr_xor (a b : BitVec 32) (n : Nat) :
    (a ^^^ b).rotateRight n = a.rotateRight n ^^^ b.rotateRight n := by
  ext i hi
  simp only [BitVec.getElem_rotateRight, BitVec.getElem_xor]
  split <;> rfl

theorem rotr_rotr (x : BitVec 32) (m n : Nat) (h : m + n < 32) :
    (x.rotateRight m).rotateRight n = x.rotateRight (m + n) := by
  ext i hi
  have hm : m % 32 = m := Nat.mod_eq_of_lt (by omega)
  have hn : n % 32 = n := Nat.mod_eq_of_lt (by omega)
  have hmn : (m + n) % 32 = m + n := Nat.mod_eq_of_lt h
  simp only [BitVec.getElem_rotateRight, hm, hn, hmn]
  split_ifs <;> (congr 1; omega)

theorem bsig0_alt (x : BitVec 32) :
    ((x.rotateRight 9 ^^^ x).rotateRight 11 ^^^ x).rotateRight 2 = bsig0 x := by
  simp only [bsig0, rotr_xor, rotr_rotr _ _ _ (by decide : 9 + 11 < 32), rotr_rotr _ _ _ (by decide : 11 + 2 < 32),
    rotr_rotr _ _ _ (by decide : 9 + 11 + 2 < 32)]
  ac_rfl

theorem rotr_11_7 (x : BitVec 32) : (x.rotateRight 11).rotateRight 7 = x.rotateRight 18 :=
  rotr_rotr x 11 7 (by decide)

theorem rotr_2_17 (x : BitVec 32) : (x.rotateRight 2).rotateRight 17 = x.rotateRight 19 :=
  rotr_rotr x 2 17 (by decide)

theorem ch_alt (e f g : BitVec 32) : g ^^^ (e &&& (f ^^^ g)) = Spec.SHA256.ch e f g := by
  ext i hi
  simp only [Spec.SHA256.ch, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases e[i] <;> cases f[i] <;> cases g[i] <;> rfl

theorem maj_alt (a b c : BitVec 32) : b ^^^ ((a ^^^ b) &&& (b ^^^ c)) = Spec.SHA256.maj a b c := by
  ext i hi
  simp only [Spec.SHA256.maj, BitVec.getElem_xor, BitVec.getElem_and]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem expand_loop_spec (B : List Word) (w : Array U32 64#usize) (t i : Usize)
    (ht : t.val ≤ 64) (hi : 16 ≤ i.val ∧ i.val ≤ t.val)
    (hinv : wv (w.val.take i.val) = Nat.repeat scheduleStep (i.val - 16) B) :
    sha256.expand_loop w t i ⦃ r =>
      wv (r.val.take t.val) = Nat.repeat scheduleStep (t.val - 16) B ⦄ := by
  unfold sha256.expand_loop
  apply loop.spec_decr_nat (measure := fun (p : Array U32 64#usize × Usize) => t.val - p.2.val)
    (inv := fun p => (16 ≤ p.2.val ∧ p.2.val ≤ t.val) ∧
      wv (p.1.val.take p.2.val) = Nat.repeat scheduleStep (p.2.val - 16) B)
  · rintro ⟨w, i⟩ ⟨hi, hinv⟩
    simp only [sha256.expand_loop.body]
    simp only at hi hinv
    split
    · rename_i hlt
      have hil : i.val < 64 := by scalar_tac
      step*
      rw [slice_get_mut_usize_some s4 i (by simp [Slice.length, s4_post]; omega)]
      simp only [core.option.Option.expect_mut, bind_ok]
      step as ⟨i_next, i_next_post⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have hv : (to_slice_mut_back (s4.set_opt i (some word))).val = w.val.set i.val word := by
        rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by simp [s4_post]),
          slice_set_opt_some_val, s4_post]
      have e : i_next.val - 16 = (i.val - 16) + 1 := by omega
      rw [e, repeat_succ, ← hinv, hv, i_next_post]
      rw [take_set_succ _ _ _ (by simp; omega)]
      simp only [scheduleStep, wv_length, List.length_take]
      have hl : min i.val w.val.length = i.val := by scalar_tac
      rw [hl]
      rw [wv_getElem! _ _ (by simp; scalar_tac), wv_getElem! _ _ (by simp; scalar_tac),
        wv_getElem! _ _ (by simp; scalar_tac), wv_getElem! _ _ (by simp; scalar_tac)]
      simp only [wv, List.map_append, List.map_cons, List.map_nil, List.getElem_take]
      congr 2
      simp [*, ssig0, ssig1, rotr_xor, rotr_11_7, rotr_2_17]
      ac_rfl
    · simp only [WP.spec_ok]
      have h1 : i.val = t.val := by scalar_tac
      rw [← h1]; exact hinv
  · exact ⟨hi, hinv⟩

theorem expand_spec (B : List Word) (w : Array U32 64#usize) (fr t : Usize)
    (ht : t.val ≤ 64) (hi : 16 ≤ fr.val ∧ fr.val ≤ t.val)
    (hinv : wv (w.val.take fr.val) = Nat.repeat scheduleStep (fr.val - 16) B) :
    sha256.expand w fr t ⦃ r =>
      wv (r.val.take t.val) = Nat.repeat scheduleStep (t.val - 16) B ⦄ := by
  unfold sha256.expand
  exact expand_loop_spec B w t fr ht hi hinv

theorem schedule_repeat_length (B : List Word) (n : Nat) :
    (Nat.repeat scheduleStep n B).length = B.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeat_succ]; simp [scheduleStep, ih]; omega

theorem schedule_repeat_take (B : List Word) (n k : Nat) (hk : k ≤ n) :
    (Nat.repeat scheduleStep n B).take (B.length + k) = Nat.repeat scheduleStep k B := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst this
    simp [Nat.repeat]
  | succ n ih =>
    by_cases h : k = n + 1
    · subst h
      rw [List.take_of_length_le (by rw [schedule_repeat_length])]
    · rw [repeat_succ]
      simp only [scheduleStep]
      rw [List.take_append_of_le_length (by rw [schedule_repeat_length]; omega)]
      exact ih (by omega)

theorem getElem!_take_drop {α} [Inhabited α] (l : List α) (off n k : Nat) (hk : k < n) :
    ((l.drop off).take n)[k]! = l[off + k]! := by
  simp [List.getElem?_drop, hk]

theorem word_block (l : Spec.Bytes) (off i : Nat) (hi : i + 3 < 64) :
    word ((l.drop off).take 64) i = word l (off + i) := by
  simp only [word]
  rw [getElem!_take_drop _ _ _ _ (by omega), getElem!_take_drop _ _ _ _ (by omega),
    getElem!_take_drop _ _ _ _ (by omega), getElem!_take_drop _ _ _ _ (by omega)]
  simp [Nat.add_assoc]

@[step]
theorem load_block_spec (data : Slice U8) (off : Usize) (hoff : off.val + 64 ≤ data.length) :
    sha256.load_block data off ⦃ r =>
      wv (r.val.take 16) = blockWords (((bytes data.val).drop off.val).take 64) ⦄ := by
  unfold sha256.load_block
  step as ⟨e, he⟩
  step as ⟨o, ho⟩
  step as ⟨block, hblock, hlen⟩
  have hbe : bytes block.val = ((bytes data.val).drop off.val).take 64 := by
    rw [hblock]
    simp [bytes, List.slice, List.map_take, List.map_drop, he]
  step with load_block_loop_spec as ⟨w1, hw⟩
  apply List.ext_getElem
  · simp [blockWords]
  · intro j h1 h2
    have hj : j < 16 := by simp at h1; omega
    have := hw j hj
    rw [getElem!_eq _ _ (by scalar_tac)] at this
    simp only [wv, blockWords, List.getElem_map, List.getElem_take, List.getElem_range]
    rw [this, hbe]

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

/-- The spec-level view of the working variables held in an array. -/
def sv (s : Array U32 8#usize) : State :=
  ((wv s.val)[0]!, (wv s.val)[1]!, (wv s.val)[2]!, (wv s.val)[3]!, (wv s.val)[4]!,
    (wv s.val)[5]!, (wv s.val)[6]!, (wv s.val)[7]!)

@[step]
theorem round_spec (a b c d e f g h k w : U32) :
    sha256.round a b c d e f g h k w ⦃ r => ∀ (W : List Word) (t : Nat),
      K[t]! = k.bv → W[t]! = w.bv →
      round W (st8 (a, b, c, d, e, f, g, h)) t = st8 (r.2, a, b, c, r.1, e, f, g) ⦄ := by
  unfold sha256.round
  step*
  intro W t hk hw
  simp only [st8, round, bsig1, ← bsig0_alt, ← ch_alt, ← maj_alt]
  simp [*]

theorem K_get (j : Nat) (h : j < sha256.K.val.length) : K[j]! = (sha256.K.val[j]'h).bv := by
  rw [← K_eq, wv_getElem!]

theorem wv_take_getElem! (l : List U32) (m t : Nat) (ht : t < m) (hl : t < l.length) :
    (wv (l.take m))[t]! = (l[t]'hl).bv := by
  rw [wv_getElem! _ _ (by simp; omega)]
  simp

theorem rounds8_spec (S : List Word) (s : Array U32 8#usize) (w : Array U32 64#usize) (i : Usize)
    (hi : i.val + 8 ≤ 64)
    (hS : ∀ t (ht : t < 64), i.val ≤ t → t < i.val + 8 → S[t]! = (w.val[t]'(by scalar_tac)).bv) :
    sha256.rounds8 s w i ⦃ r => sv r = (List.range' i.val 8).foldl (round S) (sv s) ⦄ := by
  unfold sha256.rounds8
  step*
  have h0 : sv s = st8 (a, b, c, d, e, f, g, h) := by
    have hl : s.val.length = 8 := by simp
    simp [sv, st8, wv, *]
  have hK : ∀ j (hj : j < 64), K[j]! = (sha256.K.to_slice.val[j]'(by simp; omega)).bv := by
    intro j hj; rw [K_get j (by simp; omega)]; simp
  have hW : ∀ j (hj : j < 64), i.val ≤ j → j < i.val + 8 →
      S[j]! = (w.to_slice.val[j]'(by simp; omega)).bv := by
    intro j hj h1 h2; rw [hS j hj h1 h2]; simp
  have hr : List.range' i.val 8 = [i.val, i.val+1, i.val+2, i.val+3, i.val+4, i.val+5, i.val+6, i.val+7] := by
    simp [List.range'_succ]
  rw [hr, h0]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [e1_post S i.val (by rw [hK _ (by omega)]; simp [*]) (by rw [hW _ (by omega) (by omega) (by omega)]; simp [*])]
  rw [e2_post S (i.val+1) (by rw [hK _ (by omega)]; simp [*]) (by rw [hW _ (by omega) (by omega) (by omega)]; simp [*])]
  rw [e3_post S (i.val+2) (by rw [hK _ (by omega)]; simp [*]) (by rw [hW _ (by omega) (by omega) (by omega)]; simp [*])]
  rw [e4_post S (i.val+3) (by rw [hK _ (by omega)]; simp [*]) (by rw [hW _ (by omega) (by omega) (by omega)]; simp [*])]
  rw [e5_post S (i.val+4) (by rw [hK _ (by omega)]; simp [*]) (by rw [hW _ (by omega) (by omega) (by omega)]; simp [*])]
  rw [e6_post S (i.val+5) (by rw [hK _ (by omega)]; simp [*]) (by rw [hW _ (by omega) (by omega) (by omega)]; simp [*])]
  rw [e7_post S (i.val+6) (by rw [hK _ (by omega)]; simp [*]) (by rw [hW _ (by omega) (by omega) (by omega)]; simp [*])]
  rw [e8_post S (i.val+7) (by rw [hK _ (by omega)]; simp [*]) (by rw [hW _ (by omega) (by omega) (by omega)]; simp [*])]
  simp [sv, st8, wv]

theorem foldl_range_add_range' {β} (f : β → Nat → β) (x : β) (i n : Nat) :
    (List.range (i + n)).foldl f x = (List.range' i n).foldl f ((List.range i).foldl f x) := by
  rw [List.range_add, List.foldl_append, List.range'_eq_map_range]

theorem compress_loop_spec (B : List Word) (hB : B.length = 16) (init : State)
    (w : Array U32 64#usize) (s : Array U32 8#usize) (i : Usize)
    (hi : i.val ≤ 48) (h8 : i.val % 8 = 0)
    (hw : wv (w.val.take (i.val + 16)) = Nat.repeat scheduleStep i.val B)
    (hinv : sv s = (List.range i.val).foldl (round (Nat.repeat scheduleStep 48 B)) init) :
    sha256.compress_portable_loop w s i ⦃ r =>
      wv (r.1.val.take 64) = Nat.repeat scheduleStep 48 B ∧
      sv r.2 = (List.range 48).foldl (round (Nat.repeat scheduleStep 48 B)) init ⦄ := by
  unfold sha256.compress_portable_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Array U32 64#usize × Array U32 8#usize × Usize) => 48 - p.2.2.val)
    (inv := fun p => (p.2.2.val ≤ 48 ∧ p.2.2.val % 8 = 0) ∧
      wv (p.1.val.take (p.2.2.val + 16)) = Nat.repeat scheduleStep p.2.2.val B ∧
      sv p.2.1 = (List.range p.2.2.val).foldl (round (Nat.repeat scheduleStep 48 B)) init)
  · rintro ⟨w, s, i⟩ ⟨⟨hi, h8⟩, hw, hinv⟩
    simp only [sha256.compress_portable_loop.body]
    simp only at hi hinv h8 hw
    generalize hS : Nat.repeat scheduleStep 48 B = S at *
    have hWt : ∀ t (ht : t < i.val + 16) (hl : t < w.val.length),
        S[t]! = (w.val[t]'hl).bv := by
      intro t ht hl
      have e1 : i.val + 16 = B.length + i.val := by omega
      have := schedule_repeat_take B 48 i.val (by omega)
      rw [← e1, hS, ← hw] at this
      rw [← wv_take_getElem! w.val (i.val + 16) t ht hl, ← this]
      simp [ht]
    split
    · rename_i hlt
      have hi40 : i.val + 8 ≤ 48 := by scalar_tac
      step with rounds8_spec S s w i (by omega) (fun t ht h1 h2 => hWt t (by omega) _) as ⟨s1, hs1⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with expand_spec B w i1 i2 as ⟨w1, hw1⟩
      · rw [hi1]; simpa using hw
      step as ⟨i3, hi3⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, by scalar_tac⟩
      · have e2 : i3.val + 16 = i2.val := by scalar_tac
        have e3 : i2.val - 16 = i3.val := by scalar_tac
        rw [e2, hw1, e3]
      · rw [hi3, foldl_range_add_range', ← hinv, hs1]
    · simp only [WP.spec_ok]
      have h1 : i.val = 48 := by scalar_tac
      rw [h1, show (48 : Nat) + 16 = 64 from rfl] at hw
      rw [h1] at hinv
      rw [hS] at hw
      exact ⟨hw, hinv⟩
  · exact ⟨⟨hi, h8⟩, hw, hinv⟩

@[step]
theorem compress_portable_spec (state : Array U32 8#usize) (data : Slice U8) (off : Usize)
    (hoff : off.val + 64 ≤ data.length) :
    sha256.compress_portable state data off ⦃ r =>
      wv r.val = compress (wv state.val) (((bytes data.val).drop off.val).take 64) ⦄ := by
  unfold sha256.compress_portable
  step as ⟨e, he⟩
  step
  step with load_block_spec as ⟨w, hw⟩
  generalize hB : blockWords (((bytes data.val).drop off.val).take 64) = B at *
  have hBl : B.length = 16 := by rw [← hB]; simp [blockWords]
  step with compress_loop_spec B hBl (sv state) w state 0#usize (by simp) (by simp)
    (by simpa [Nat.repeat] using hw) (by simp) as ⟨w1, s, hw1, hs⟩
  generalize hS : Nat.repeat scheduleStep 48 B = S at *
  have hWt : ∀ t (ht : t < 64) (hl : t < w1.val.length), S[t]! = (w1.val[t]'hl).bv := by
    intro t ht hl
    rw [← hw1, wv_take_getElem! w1.val 64 t ht hl]
  step with rounds8_spec S s w1 48#usize (by simp) (fun t ht _ _ => hWt t ht _) as ⟨s1, hs1⟩
  step with rounds8_spec S s1 w1 56#usize (by simp) (fun t ht _ _ => hWt t ht _) as ⟨s2, hs2⟩
  have hfold : sv s2 = (List.range 64).foldl (round S) (sv state) := by
    rw [hs2, hs1, hs]
    rw [show (64 : Nat) = 56 + 8 from rfl, foldl_range_add_range' _ _ 56 8,
      show (56 : Nat) = 48 + 8 from rfl, foldl_range_add_range' _ _ 48 8]
  step*
  simp only [Spec.SHA256.compress, schedule]
  rw [hB, hS]
  change _ = (match (List.range 64).foldl (round S) (sv state) with
    | (a, b, c, d, e, f, g, h) => _)
  rw [← hfold]
  have hl : s2.val.length = 8 := by simp
  have hl2 : state.val.length = 8 := by simp
  simp [sv, wv, hl, hl2] at hfold
  simp [wv, hl, hl2, *]
  rw [← hfold]
  simp

end slhdsa
