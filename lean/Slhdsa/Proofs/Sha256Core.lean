import Slhdsa.Proofs.Basic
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
  step*
  simp only [word]
  rw [bytes_getElem! _ _ (by scalar_tac), bytes_getElem! _ _ (by scalar_tac),
    bytes_getElem! _ _ (by scalar_tac), bytes_getElem! _ _ (by scalar_tac)]
  simp [*, be32_eq]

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
    step*
    · subst a_post
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      by_cases hji : j = i.val
      · subst hji; simp_lists; simp [*]
      · have : j < i.val := by scalar_tac
        have h' := hinv j this
        rw [getElem!_eq _ _ (by scalar_tac)] at h'
        simp_lists; exact h'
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
    step*
    · subst a_post
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have e : i18.val - 16 = (i.val - 16) + 1 := by scalar_tac
      rw [e, repeat_succ, ← hinv, i18_post]
      simp only [Array.set_val_eq]
      rw [take_set_succ _ _ _ (by scalar_tac)]
      simp only [scheduleStep, wv_length, List.length_take]
      have hl : min i.val w.val.length = i.val := by scalar_tac
      rw [hl]
      rw [wv_getElem! _ _ (by simp; scalar_tac), wv_getElem! _ _ (by simp; scalar_tac),
        wv_getElem! _ _ (by simp; scalar_tac), wv_getElem! _ _ (by simp; scalar_tac)]
      simp only [wv, List.map_append, List.map_cons, List.map_nil, List.getElem_take]
      congr 2
      simp [*, ssig0, ssig1, rotr_xor, rotr_11_7, rotr_2_17]
      ac_rfl
  · exact ⟨hi, hinv⟩

@[step]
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

@[step]
theorem load_block_spec (data : Slice U8) (off : Usize) (hoff : off.val + 64 ≤ data.length) :
    sha256.load_block data off ⦃ r =>
      wv (r.val.take 16) = blockWords (((bytes data.val).drop off.val).take 64) ⦄ := by
  unfold sha256.load_block
  step as ⟨e, he⟩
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

theorem foldl_range_add8 {β} (f : β → Nat → β) (x : β) (i : Nat) :
    (List.range (i + 8)).foldl f x =
      f (f (f (f (f (f (f (f ((List.range i).foldl f x) i) (i + 1)) (i + 2)) (i + 3)) (i + 4))
        (i + 5)) (i + 6)) (i + 7) := by
  simp only [show i + 8 = i + 7 + 1 from rfl, show i + 7 = i + 6 + 1 from rfl,
    show i + 6 = i + 5 + 1 from rfl, show i + 5 = i + 4 + 1 from rfl,
    show i + 4 = i + 3 + 1 from rfl, show i + 3 = i + 2 + 1 from rfl,
    show i + 2 = i + 1 + 1 from rfl, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

theorem wv_take_getElem! (l : List U32) (m t : Nat) (ht : t < m) (hl : t < l.length) :
    (wv (l.take m))[t]! = (l[t]'hl).bv := by
  rw [wv_getElem! _ _ (by simp; omega)]
  simp

theorem compress_loop_spec (B : List Word) (hB : B.length = 16) (init : State)
    (w : Array U32 64#usize) (a b c d e f g h : U32) (i : Usize) (hi : i.val ≤ 64)
    (h8 : i.val % 8 = 0)
    (hw : wv (w.val.take (min (i.val + 16) 64)) = Nat.repeat scheduleStep (min (i.val + 16) 64 - 16) B)
    (hinv : st8 (a, b, c, d, e, f, g, h) =
      (List.range i.val).foldl (round (Nat.repeat scheduleStep 48 B)) init) :
    sha256.compress_portable_loop w a b c d e f g h i ⦃ r =>
      st8 r = (List.range 64).foldl (round (Nat.repeat scheduleStep 48 B)) init ⦄ := by
  unfold sha256.compress_portable_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Array U32 64#usize × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × Usize) =>
      64 - p.2.2.2.2.2.2.2.2.2.val)
    (inv := fun p => (p.2.2.2.2.2.2.2.2.2.val ≤ 64 ∧ p.2.2.2.2.2.2.2.2.2.val % 8 = 0) ∧
      wv (p.1.val.take (min (p.2.2.2.2.2.2.2.2.2.val + 16) 64)) =
        Nat.repeat scheduleStep (min (p.2.2.2.2.2.2.2.2.2.val + 16) 64 - 16) B ∧
      st8 (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1,
        p.2.2.2.2.2.2.2.2.1) =
        (List.range p.2.2.2.2.2.2.2.2.2.val).foldl (round (Nat.repeat scheduleStep 48 B)) init)
  · rintro ⟨w, a, b, c, d, e, f, g, h, i⟩ ⟨⟨hi, h8⟩, hw, hinv⟩
    simp only [sha256.compress_portable_loop.body]
    simp only at hi hinv h8 hw
    have hi7 : i.val + 7 < 64 ∨ 64 ≤ i.val := by omega
    generalize hS : Nat.repeat scheduleStep 48 B = S at *
    have hWt : ∀ t (ht : t < min (i.val + 16) 64) (hl : t < w.val.length),
        S[t]! = (w.val[t]'hl).bv := by
      intro t ht hl
      have e1 : (min (i.val + 16) 64) = B.length + (min (i.val + 16) 64 - 16) := by omega
      have := schedule_repeat_take B 48 (min (i.val + 16) 64 - 16) (by omega)
      rw [← e1, hS, ← hw] at this
      rw [← wv_take_getElem! w.val (min (i.val + 16) 64) t ht hl, ← this]
      simp [ht]
    step*
    have hst : st8 (a8, a7, a6, a5, e8, e7, e6, e5) =
        List.foldl (round S) init (List.range (i.val + 8)) := by
      rw [foldl_range_add8, ← hinv, ← i3_post, ← i6_post, ← i9_post, ← i12_post,
        ← i15_post, ← i18_post, ← i21_post]
      rw [e1_post S i.val (by rw [i1_post]; exact K_get _ _) (by rw [i2_post]; exact hWt _ (by scalar_tac) _)]
      rw [e2_post S i3.val (by rw [i4_post]; exact K_get _ _) (by rw [i5_post]; exact hWt _ (by scalar_tac) _)]
      rw [e3_post S i6.val (by rw [i7_post]; exact K_get _ _) (by rw [i8_post]; exact hWt _ (by scalar_tac) _)]
      rw [e4_post S i9.val (by rw [i10_post]; exact K_get _ _) (by rw [i11_post]; exact hWt _ (by scalar_tac) _)]
      rw [e5_post S i12.val (by rw [i13_post]; exact K_get _ _) (by rw [i14_post]; exact hWt _ (by scalar_tac) _)]
      rw [e6_post S i15.val (by rw [i16_post]; exact K_get _ _) (by rw [i17_post]; exact hWt _ (by scalar_tac) _)]
      rw [e7_post S i18.val (by rw [i19_post]; exact K_get _ _) (by rw [i20_post]; exact hWt _ (by scalar_tac) _)]
      rw [e8_post S i21.val (by rw [i22_post]; exact K_get _ _) (by rw [i23_post]; exact hWt _ (by scalar_tac) _)]
    clear e1_post e2_post e3_post e4_post e5_post e6_post e7_post e8_post i1_post i2_post i4_post i5_post i7_post i8_post i10_post i11_post i13_post i14_post i16_post i17_post i19_post i20_post i22_post i23_post hWt hinv
    split
    · step as ⟨j, hj⟩
      step with expand_spec B as ⟨w1, hw1⟩
      step*
      refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, by scalar_tac⟩
      · have hm : min (i25.val + 16) 64 = j.val := by scalar_tac
        rw [hm]; exact hw1
      · rw [i25_post]; exact hst
    · step*
      refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, by scalar_tac⟩
      · have hm : min (i25.val + 16) 64 = min (i.val + 16) 64 := by scalar_tac
        rw [hm]; exact hw
      · rw [i25_post]; exact hst
  · exact ⟨⟨hi, h8⟩, hw, hinv⟩

@[step]
theorem compress_portable_spec (state : Array U32 8#usize) (data : Slice U8) (off : Usize)
    (hoff : off.val + 64 ≤ data.length) :
    sha256.compress_portable state data off ⦃ r =>
      wv r.val = compress (wv state.val) (((bytes data.val).drop off.val).take 64) ⦄ := by
  unfold sha256.compress_portable
  step as ⟨w, hw⟩
  step*
  step with compress_loop_spec (blockWords (((bytes data.val).drop off.val).take 64))
      (by simp [blockWords]) (st8 (a, b, c, d, e, f, g, h))
    as ⟨a1, b1, c1, d1, e1, f1, g1, h1, hr⟩
  · simpa [Nat.repeat] using hw
  · simp
  step*
  simp only [Spec.SHA256.compress, schedule]
  have hs : ∀ j (hj : j < 8), (wv state.val)[j]! = (state.val[j]'(by scalar_tac)).bv :=
    fun j hj => wv_getElem! _ _ _
  rw [hs 0 (by omega), hs 1 (by omega), hs 2 (by omega), hs 3 (by omega), hs 4 (by omega),
    hs 5 (by omega), hs 6 (by omega), hs 7 (by omega)]
  simp only [st8] at hr
  simp only [a_post, b_post, c_post, d_post, e_post, f_post, g_post, h_post] at hr
  rw [← hr]
  simp [wv, *]

theorem getElem!_take_drop {α} [Inhabited α] (l : List α) (off n k : Nat) (hk : k < n) :
    ((l.drop off).take n)[k]! = l[off + k]! := by
  simp [List.getElem?_drop, hk]

end slhdsa
