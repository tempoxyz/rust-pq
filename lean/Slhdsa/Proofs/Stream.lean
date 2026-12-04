import Slhdsa.Proofs.Hash
open Aeneas Aeneas.Std Result

/-! The hash streams of `hash.rs`: SHA-256 and SHA-512 of a message given piece by piece
(`Sha256Stream`, `Sha512Stream`). A stream holds the message absorbed so far: its whole blocks
compressed into the state, the rest buffered. -/

namespace slhdsa

theorem take_setSlice_eq {α} (l s : List α) (i : Nat) (h : i + s.length ≤ l.length) :
    (l.setSlice! i s).take (i + s.length) = l.take i ++ s := by
  have hn : min s.length (l.length - i) = s.length := by omega
  unfold List.setSlice!
  simp only [hn, List.take_length]
  rw [List.take_left' (by simp; omega)]


section Sha256
open Spec.SHA256

/-- Splitting off whole blocks commutes with hashing them. -/
theorem hashFrom_append_blocks (st : List Word) (A P : Spec.Bytes) (hA : A.length % 64 = 0) :
    hashFrom st (A ++ P) = hashFrom (hashFrom st A) P := by
  obtain ⟨n, hn⟩ : ∃ n, A.length / 64 = n := ⟨_, rfl⟩
  induction n generalizing st A with
  | zero =>
    have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hA0; simp [hashFrom]
  | succ k ih =>
    have hB : (A.take 64).length = 64 := by simp; omega
    have e : A = A.take 64 ++ A.drop 64 := (List.take_append_drop 64 A).symm
    rw [e, List.append_assoc, hashFrom_append64 _ _ _ hB, hashFrom_append64 _ _ _ hB]
    exact ih _ _ (by simp; omega) (by simp; omega)

/-- Padding commutes with splitting off whole blocks. -/
theorem padFrom_append_blocks (pre : Nat) (A m : Spec.Bytes) (hA : A.length % 64 = 0) :
    padFrom pre (A ++ m) = A ++ padFrom (pre + A.length) m := by
  obtain ⟨n, hn⟩ : ∃ n, A.length / 64 = n := ⟨_, rfl⟩
  induction n generalizing pre A with
  | zero =>
    have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hA0; simp
  | succ k ih =>
    have hB : (A.take 64).length = 64 := by simp; omega
    have e : A = A.take 64 ++ A.drop 64 := (List.take_append_drop 64 A).symm
    have hl : A.length = 64 + (A.drop 64).length := by simp; omega
    rw [e, List.append_assoc, padFrom_append64 _ _ _ hB, ih _ _ (by simp; omega) (by simp; omega),
      ← List.append_assoc, ← e, hl, Nat.add_assoc]

/-- Hashing a message whose first `k` bytes (whole blocks) are compressed already. -/
theorem hashFrom_padFrom_split (S0 : List Word) (pre : Nat) (X : Spec.Bytes) (k : Nat)
    (hk : k % 64 = 0) (hkl : k ≤ X.length) :
    hashFrom S0 (padFrom pre X) =
      hashFrom (hashFrom S0 (X.take k)) (padFrom (pre + k) (X.drop k)) := by
  have hl : (X.take k).length = k := by simp; omega
  conv_lhs => rw [← List.take_append_drop k X]
  rw [padFrom_append_blocks _ _ _ (by rw [hl]; exact hk),
    hashFrom_append_blocks _ _ _ (by rw [hl]; exact hk), hl]

/-- One more block of the message, compressed. -/
theorem hashFrom_take_add64 (S0 : List Word) (Y : Spec.Bytes) (k : Nat) (hk : k % 64 = 0)
    (hkl : k + 64 ≤ Y.length) :
    hashFrom S0 (Y.take (k + 64)) = compress (hashFrom S0 (Y.take k)) ((Y.drop k).take 64) := by
  have hl : (Y.take k).length = k := by simp; omega
  rw [List.take_add, hashFrom_append_blocks _ _ _ (by rw [hl]; exact hk),
    hashFrom_one _ _ (by simp; omega)]

/-- `s` is the SHA-256 stream of the message `X`, resumed from the state `S0` after `pre`
bytes: the whole blocks of `X` are compressed into its state, and the rest is buffered. -/
def Holds256 (s : hash.Sha256Stream) (S0 : List Word) (pre : Nat) (X : Spec.Bytes) : Prop :=
  s.fill.val < 64 ∧ s.fill.val ≤ X.length ∧ (X.length - s.fill.val) % 64 = 0 ∧
  s.compressed.val = pre + (X.length - s.fill.val) ∧
  wv s.state.val = hashFrom S0 (X.take (X.length - s.fill.val)) ∧
  bytes (s.buf.val.take s.fill.val) = X.drop (X.length - s.fill.val)

@[step]
theorem Sha256Stream.resume_spec (state : Array U32 8#usize) (pre : Usize) :
    hash.Sha256Stream.resume state pre ⦃ s => Holds256 s (wv state.val) pre.val [] ⦄ := by
  unfold hash.Sha256Stream.resume
  simp [Holds256, hashFrom]

theorem Sha256Stream.absorb_loop_spec (m : Slice U8) (S0 : List Word) (Y : Spec.Bytes) (c pre : Nat)
    (state : Array U32 8#usize) (cmp a : Usize)
    (hY : Y.drop c = bytes m.val) (hYl : Y.length = c + m.length)
    (hmod : (c + a.val) % 64 = 0) (hle : a.val ≤ m.length) (hcmp : cmp.val = pre + c + a.val)
    (hmax : pre + Y.length + 64 ≤ Usize.max)
    (hinv : wv state.val = hashFrom S0 (Y.take (c + a.val))) :
    hash.Sha256Stream.absorb_loop m state cmp a ⦃ r =>
      r.2.2.val ≤ m.length ∧ m.length - r.2.2.val < 64 ∧ (c + r.2.2.val) % 64 = 0 ∧
      r.2.1.val = pre + c + r.2.2.val ∧ wv r.1.val = hashFrom S0 (Y.take (c + r.2.2.val)) ⦄ := by
  unfold hash.Sha256Stream.absorb_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Array U32 8#usize × Usize × Usize) => m.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ m.length ∧ (c + q.2.2.val) % 64 = 0 ∧
      q.2.1.val = pre + c + q.2.2.val ∧ wv q.1.val = hashFrom S0 (Y.take (c + q.2.2.val)))
  · rintro ⟨st, cm, at0⟩ ⟨hle, hmod, hcm, hinv⟩
    simp only [hash.Sha256Stream.absorb_loop.body]
    simp only at hle hmod hcm hinv
    step*
    · refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [state1_post, hinv, show c + at1.val = c + at0.val + 64 by scalar_tac,
        hashFrom_take_add64 _ _ _ hmod (by scalar_tac)]
      congr 2
      rw [← List.drop_drop, hY]
  · exact ⟨hle, hmod, hcmp, hinv⟩

@[step]
theorem Sha256Stream.absorb_spec (s : hash.Sha256Stream) (S0 : List Word) (pre : Nat)
    (X : Spec.Bytes) (h : Holds256 s S0 pre X) (m : Slice U8)
    (hmax : pre + X.length + m.length + 64 ≤ Usize.max) :
    hash.Sha256Stream.absorb s m ⦃ s' => Holds256 s' S0 pre (X ++ bytes m.val) ⦄ := by
  obtain ⟨hf, hfl, hmod, hcmp, hst, hbuf⟩ := h
  have hbl : s.buf.val.length = 64 := by simp
  unfold hash.Sha256Stream.absorb
  step as ⟨ room, room_post ⟩
  split
  · rename_i hlt
    step as ⟨ i2, i2_post ⟩
    step as ⟨ sl, back, sl_post1, sl_post2, sl_back ⟩
    step as ⟨ s1, s1_post ⟩
    · scalar_tac
    step as ⟨ i4, i4_post ⟩
    have hml : m.length < 64 - s.fill.val := by scalar_tac
    simp only [Holds256, List.length_append, bytes_length]
    have hk : X.length + m.length - i4.val = X.length - s.fill.val := by scalar_tac
    rw [hk]
    refine ⟨by scalar_tac, by scalar_tac, hmod, hcmp, ?_, ?_⟩
    · rw [List.take_append_of_le_length (by omega)]; exact hst
    · have e : s.fill.val + m.len.val = s.fill.val + m.val.length := by simp
      have hml' : s.fill.val + m.val.length ≤ s.buf.val.length := by
        rw [hbl]; simp only [Slice.length] at hml; omega
      rw [sl_back, s1_post, i4_post, e, take_setSlice_eq _ _ _ hml', bytes_append, hbuf,
        List.drop_append_of_le_length (by omega)]
  · rename_i hge
    have hge' : 64 - s.fill.val ≤ m.length := by scalar_tac
    have hX : X.length = (X.length - s.fill.val) + s.fill.val := by omega
    step as ⟨ sl, back, sl_post1, sl_post2, sl_back ⟩
    step as ⟨ s1, s1_post1, s1_post2 ⟩
    step as ⟨ s2, s2_post ⟩
    step as ⟨ s3, s3_post ⟩
    have hs1 : s1.val.length = 64 - s.fill.val := by
      have h := s1_post2
      simp only [Slice.length, room_post] at h
      simpa using h
    have ha : (back s2).val = s.buf.val.take s.fill.val ++ s1.val := by
      have hl : s.fill.val + s1.val.length = s.buf.val.length := by rw [hbl, hs1]; omega
      have h := take_setSlice_eq s.buf.val s1.val s.fill.val (by omega)
      rw [hl, List.take_of_length_le (by simp)] at h
      rw [sl_back, s2_post, ← h]
    have hfirst : ((X ++ bytes m.val).drop (X.length - s.fill.val)).take 64 = bytes (back s2).val := by
      rw [ha, bytes_append, hbuf, s1_post1, List.drop_append_of_le_length (by omega),
        List.take_append]
      have : (List.drop (X.length - s.fill.val) X).length = s.fill.val := by simp; omega
      rw [this, List.take_of_length_le (by omega)]
      simp [List.slice, room_post]
    step as ⟨ st, st_post ⟩
    step as ⟨ d1, d1_post ⟩
    have hmL : 64 - s.fill.val ≤ m.val.length := by simp only [Slice.length] at hge'; omega
    have hinv : wv st.val = hashFrom S0 ((X ++ bytes m.val).take (X.length + room.val)) := by
      rw [st_post, show X.length + room.val = (X.length - s.fill.val) + 64 by rw [room_post]; omega,
        hashFrom_take_add64 _ _ _ hmod (by simp only [List.length_append, bytes_length]; omega),
        List.take_append_of_le_length (by omega), ← hst, hfirst, s3_post]
      simp only [Array.val_to_slice, List.drop_zero]
      rw [List.take_of_length_le (by simp)]
    step with Sha256Stream.absorb_loop_spec m S0 (X ++ bytes m.val) X.length pre st d1 room
      (by simp) (by simp) (by rw [room_post]; omega) (by rw [room_post]; simp only [Slice.length]; omega)
      (by rw [d1_post, hcmp, room_post]; omega)
      (by simp only [List.length_append, bytes_length]; simp only [Slice.length] at hmax; omega) hinv
      as ⟨ st1, d2, at1, hat1, hlt1, hmod1, hd2, hst1 ⟩
    step as ⟨ rest, rest_post ⟩
    step as ⟨ sl4, back4, sl4_post1, sl4_post2, sl4_back ⟩
    step as ⟨ s5, s5_post1, s5_post2 ⟩
    step as ⟨ s6, s6_post ⟩
    have hmlen : m.len.val = m.val.length := by simp
    have hrest : rest.val = m.val.length - at1.val := by rw [rest_post, hmlen]
    have hat1' : at1.val ≤ m.val.length := by simpa [Slice.length] using hat1
    have hlt1' : m.val.length - at1.val < 64 := by simpa [Slice.length] using hlt1
    simp only [Holds256, List.length_append, bytes_length]
    have hk : X.length + m.val.length - rest.val = X.length + at1.val := by omega
    rw [hk]
    refine ⟨by omega, by omega, hmod1, by rw [hd2]; omega, hst1, ?_⟩
    have hs5 : s5.val.length = rest.val := by
      have h := s5_post2
      simp only [Slice.length] at h
      omega
    have hbl2 : (back s2).val.length = 64 := by simp
    have h6 := take_setSlice_eq (back s2).val s5.val 0 (by omega)
    simp only [Nat.zero_add, List.take_zero, List.nil_append] at h6
    rw [sl4_back, s6_post, ← hs5, h6, s5_post1, List.drop_append]
    simp only [List.slice, bytes_take, bytes_drop, hmlen]
    have hd0 : X.drop (X.length + at1.val) = [] := List.drop_eq_nil_of_le (by omega)
    rw [List.take_of_length_le (by simp), hd0, Nat.add_sub_cancel_left, List.nil_append]

@[step]
theorem Sha256Stream.finish_spec (s : hash.Sha256Stream) (S0 : List Word) (pre : Nat)
    (X : Spec.Bytes) (h : Holds256 s S0 pre X) (hpre : pre % 64 = 0)
    (hmax : Room (pre + X.length) 72) :
    hash.Sha256Stream.finish s ⦃ d => bytes d.val = ser (hashFrom S0 (padFrom pre X)) ⦄ := by
  obtain ⟨hf, hfl, hmod, hcmp, hst, hbuf⟩ := h
  unfold hash.Sha256Stream.finish
  step as ⟨ b, b_post1, b_post2 ⟩
  have hbv : bytes b.val = X.drop (X.length - s.fill.val) := by
    rw [b_post1, ← hbuf]; simp [List.slice]
  have hbl : b.val.length = s.fill.val := by
    have := congrArg List.length hbv; simp at this; omega
  step with sha256_from_spec as ⟨ d, d_post ⟩
  rw [d_post, hst, hcmp, hbv, ← hashFrom_padFrom_split _ _ _ _ hmod (by omega)]

end Sha256

namespace S512
open Spec.SHA512

/-- Splitting off whole blocks commutes with hashing them. -/
theorem hashFrom_append_blocks (st : List Word) (A P : Spec.Bytes) (hA : A.length % 128 = 0) :
    hashFrom st (A ++ P) = hashFrom (hashFrom st A) P := by
  obtain ⟨n, hn⟩ : ∃ n, A.length / 128 = n := ⟨_, rfl⟩
  induction n generalizing st A with
  | zero =>
    have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hA0; simp [hashFrom]
  | succ k ih =>
    have hB : (A.take 128).length = 128 := by simp; omega
    have e : A = A.take 128 ++ A.drop 128 := (List.take_append_drop 128 A).symm
    rw [e, List.append_assoc, hashFrom_append128 _ _ _ hB, hashFrom_append128 _ _ _ hB]
    exact ih _ _ (by simp; omega) (by simp; omega)

/-- Padding commutes with splitting off whole blocks. -/
theorem padFrom_append_blocks (pre : Nat) (A m : Spec.Bytes) (hA : A.length % 128 = 0) :
    padFrom pre (A ++ m) = A ++ padFrom (pre + A.length) m := by
  obtain ⟨n, hn⟩ : ∃ n, A.length / 128 = n := ⟨_, rfl⟩
  induction n generalizing pre A with
  | zero =>
    have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hA0; simp
  | succ k ih =>
    have hB : (A.take 128).length = 128 := by simp; omega
    have e : A = A.take 128 ++ A.drop 128 := (List.take_append_drop 128 A).symm
    have hl : A.length = 128 + (A.drop 128).length := by simp; omega
    rw [e, List.append_assoc, padFrom_append128 _ _ _ hB, ih _ _ (by simp; omega) (by simp; omega),
      ← List.append_assoc, ← e, hl, Nat.add_assoc]

/-- Hashing a message whose first `k` bytes (whole blocks) are compressed already. -/
theorem hashFrom_padFrom_split (S0 : List Word) (pre : Nat) (X : Spec.Bytes) (k : Nat)
    (hk : k % 128 = 0) (hkl : k ≤ X.length) :
    hashFrom S0 (padFrom pre X) =
      hashFrom (hashFrom S0 (X.take k)) (padFrom (pre + k) (X.drop k)) := by
  have hl : (X.take k).length = k := by simp; omega
  conv_lhs => rw [← List.take_append_drop k X]
  rw [padFrom_append_blocks _ _ _ (by rw [hl]; exact hk),
    hashFrom_append_blocks _ _ _ (by rw [hl]; exact hk), hl]

/-- One more block of the message, compressed. -/
theorem hashFrom_take_add128 (S0 : List Word) (Y : Spec.Bytes) (k : Nat) (hk : k % 128 = 0)
    (hkl : k + 128 ≤ Y.length) :
    hashFrom S0 (Y.take (k + 128)) = compress (hashFrom S0 (Y.take k)) ((Y.drop k).take 128) := by
  have hl : (Y.take k).length = k := by simp; omega
  rw [List.take_add, hashFrom_append_blocks _ _ _ (by rw [hl]; exact hk),
    hashFrom512_one _ _ (by simp; omega)]

/-- `s` is the SHA-512 stream of the message `X`, resumed from the state `S0` after `pre`
bytes: the whole blocks of `X` are compressed into its state, and the rest is buffered. -/
def Holds512 (s : hash.Sha512Stream) (S0 : List Word) (pre : Nat) (X : Spec.Bytes) : Prop :=
  s.fill.val < 128 ∧ s.fill.val ≤ X.length ∧ (X.length - s.fill.val) % 128 = 0 ∧
  s.compressed.val = pre + (X.length - s.fill.val) ∧
  wv s.state.val = hashFrom S0 (X.take (X.length - s.fill.val)) ∧
  bytes (s.buf.val.take s.fill.val) = X.drop (X.length - s.fill.val)

@[step]
theorem Sha512Stream.resume_spec (state : Array U64 8#usize) (pre : Usize) :
    hash.Sha512Stream.resume state pre ⦃ s => Holds512 s (wv state.val) pre.val [] ⦄ := by
  unfold hash.Sha512Stream.resume
  simp [Holds512, hashFrom]

theorem Sha512Stream.absorb_loop_spec (m : Slice U8) (S0 : List Word) (Y : Spec.Bytes) (c pre : Nat)
    (state : Array U64 8#usize) (cmp a : Usize)
    (hY : Y.drop c = bytes m.val) (hYl : Y.length = c + m.length)
    (hmod : (c + a.val) % 128 = 0) (hle : a.val ≤ m.length) (hcmp : cmp.val = pre + c + a.val)
    (hmax : pre + Y.length + 128 ≤ Usize.max)
    (hinv : wv state.val = hashFrom S0 (Y.take (c + a.val))) :
    hash.Sha512Stream.absorb_loop m state cmp a ⦃ r =>
      r.2.2.val ≤ m.length ∧ m.length - r.2.2.val < 128 ∧ (c + r.2.2.val) % 128 = 0 ∧
      r.2.1.val = pre + c + r.2.2.val ∧ wv r.1.val = hashFrom S0 (Y.take (c + r.2.2.val)) ⦄ := by
  unfold hash.Sha512Stream.absorb_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Array U64 8#usize × Usize × Usize) => m.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ m.length ∧ (c + q.2.2.val) % 128 = 0 ∧
      q.2.1.val = pre + c + q.2.2.val ∧ wv q.1.val = hashFrom S0 (Y.take (c + q.2.2.val)))
  · rintro ⟨st, cm, at0⟩ ⟨hle, hmod, hcm, hinv⟩
    simp only [hash.Sha512Stream.absorb_loop.body]
    simp only at hle hmod hcm hinv
    step*
    · refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [state1_post, hinv, show c + at1.val = c + at0.val + 128 by scalar_tac,
        hashFrom_take_add128 _ _ _ hmod (by scalar_tac)]
      congr 2
      rw [← List.drop_drop, hY]
  · exact ⟨hle, hmod, hcmp, hinv⟩

@[step]
theorem Sha512Stream.absorb_spec (s : hash.Sha512Stream) (S0 : List Word) (pre : Nat)
    (X : Spec.Bytes) (h : Holds512 s S0 pre X) (m : Slice U8)
    (hmax : pre + X.length + m.length + 128 ≤ Usize.max) :
    hash.Sha512Stream.absorb s m ⦃ s' => Holds512 s' S0 pre (X ++ bytes m.val) ⦄ := by
  obtain ⟨hf, hfl, hmod, hcmp, hst, hbuf⟩ := h
  have hbl : s.buf.val.length = 128 := by simp
  unfold hash.Sha512Stream.absorb
  step as ⟨ room, room_post ⟩
  split
  · rename_i hlt
    step as ⟨ i2, i2_post ⟩
    step as ⟨ sl, back, sl_post1, sl_post2, sl_back ⟩
    step as ⟨ s1, s1_post ⟩
    · scalar_tac
    step as ⟨ i4, i4_post ⟩
    have hml : m.length < 128 - s.fill.val := by scalar_tac
    simp only [Holds512, List.length_append, bytes_length]
    have hk : X.length + m.length - i4.val = X.length - s.fill.val := by scalar_tac
    rw [hk]
    refine ⟨by scalar_tac, by scalar_tac, hmod, hcmp, ?_, ?_⟩
    · rw [List.take_append_of_le_length (by omega)]; exact hst
    · have e : s.fill.val + m.len.val = s.fill.val + m.val.length := by simp
      have hml' : s.fill.val + m.val.length ≤ s.buf.val.length := by
        rw [hbl]; simp only [Slice.length] at hml; omega
      rw [sl_back, s1_post, i4_post, e, take_setSlice_eq _ _ _ hml', bytes_append, hbuf,
        List.drop_append_of_le_length (by omega)]
  · rename_i hge
    have hge' : 128 - s.fill.val ≤ m.length := by scalar_tac
    have hX : X.length = (X.length - s.fill.val) + s.fill.val := by omega
    step as ⟨ sl, back, sl_post1, sl_post2, sl_back ⟩
    step as ⟨ s1, s1_post1, s1_post2 ⟩
    step as ⟨ s2, s2_post ⟩
    step as ⟨ s3, s3_post ⟩
    have hs1 : s1.val.length = 128 - s.fill.val := by
      have h := s1_post2
      simp only [Slice.length, room_post] at h
      simpa using h
    have ha : (back s2).val = s.buf.val.take s.fill.val ++ s1.val := by
      have hl : s.fill.val + s1.val.length = s.buf.val.length := by rw [hbl, hs1]; omega
      have h := take_setSlice_eq s.buf.val s1.val s.fill.val (by omega)
      rw [hl, List.take_of_length_le (by simp)] at h
      rw [sl_back, s2_post, ← h]
    have hfirst : ((X ++ bytes m.val).drop (X.length - s.fill.val)).take 128 = bytes (back s2).val := by
      rw [ha, bytes_append, hbuf, s1_post1, List.drop_append_of_le_length (by omega),
        List.take_append]
      have : (List.drop (X.length - s.fill.val) X).length = s.fill.val := by simp; omega
      rw [this, List.take_of_length_le (by omega)]
      simp [List.slice, room_post]
    step as ⟨ st, st_post ⟩
    step as ⟨ d1, d1_post ⟩
    have hmL : 128 - s.fill.val ≤ m.val.length := by simp only [Slice.length] at hge'; omega
    have hinv : wv st.val = hashFrom S0 ((X ++ bytes m.val).take (X.length + room.val)) := by
      rw [st_post, show X.length + room.val = (X.length - s.fill.val) + 128 by rw [room_post]; omega,
        hashFrom_take_add128 _ _ _ hmod (by simp only [List.length_append, bytes_length]; omega),
        List.take_append_of_le_length (by omega), ← hst, hfirst, s3_post]
      simp only [Array.val_to_slice, List.drop_zero]
      rw [List.take_of_length_le (by simp)]
    step with Sha512Stream.absorb_loop_spec m S0 (X ++ bytes m.val) X.length pre st d1 room
      (by simp) (by simp) (by rw [room_post]; omega) (by rw [room_post]; simp only [Slice.length]; omega)
      (by rw [d1_post, hcmp, room_post]; omega)
      (by simp only [List.length_append, bytes_length]; simp only [Slice.length] at hmax; omega) hinv
      as ⟨ st1, d2, at1, hat1, hlt1, hmod1, hd2, hst1 ⟩
    step as ⟨ rest, rest_post ⟩
    step as ⟨ sl4, back4, sl4_post1, sl4_post2, sl4_back ⟩
    step as ⟨ s5, s5_post1, s5_post2 ⟩
    step as ⟨ s6, s6_post ⟩
    have hmlen : m.len.val = m.val.length := by simp
    have hrest : rest.val = m.val.length - at1.val := by rw [rest_post, hmlen]
    have hat1' : at1.val ≤ m.val.length := by simpa [Slice.length] using hat1
    have hlt1' : m.val.length - at1.val < 128 := by simpa [Slice.length] using hlt1
    simp only [Holds512, List.length_append, bytes_length]
    have hk : X.length + m.val.length - rest.val = X.length + at1.val := by omega
    rw [hk]
    refine ⟨by omega, by omega, hmod1, by rw [hd2]; omega, hst1, ?_⟩
    have hs5 : s5.val.length = rest.val := by
      have h := s5_post2
      simp only [Slice.length] at h
      omega
    have hbl2 : (back s2).val.length = 128 := by simp
    have h6 := take_setSlice_eq (back s2).val s5.val 0 (by omega)
    simp only [Nat.zero_add, List.take_zero, List.nil_append] at h6
    rw [sl4_back, s6_post, ← hs5, h6, s5_post1, List.drop_append]
    simp only [List.slice, bytes_take, bytes_drop, hmlen]
    have hd0 : X.drop (X.length + at1.val) = [] := List.drop_eq_nil_of_le (by omega)
    rw [List.take_of_length_le (by simp), hd0, Nat.add_sub_cancel_left, List.nil_append]

@[step]
theorem Sha512Stream.finish_spec (s : hash.Sha512Stream) (S0 : List Word) (pre : Nat)
    (X : Spec.Bytes) (h : Holds512 s S0 pre X) (hmax : pre + X.length + 144 ≤ Usize.max) :
    hash.Sha512Stream.finish s ⦃ d => bytes d.val = ser (hashFrom S0 (padFrom pre X)) ⦄ := by
  obtain ⟨hf, hfl, hmod, hcmp, hst, hbuf⟩ := h
  unfold hash.Sha512Stream.finish
  step as ⟨ b, b_post1, b_post2 ⟩
  have hbv : bytes b.val = X.drop (X.length - s.fill.val) := by
    rw [b_post1, ← hbuf]; simp [List.slice]
  have hbl : b.val.length = s.fill.val := by
    have := congrArg List.length hbv; simp at this; omega
  step with sha512_from_spec as ⟨ d, d_post ⟩
  rw [d_post, hst, hcmp, hbv, ← hashFrom_padFrom_split _ _ _ _ hmod (by omega)]

end S512

end slhdsa
