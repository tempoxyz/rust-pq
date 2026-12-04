import Slhdsa.Proofs.CompressTop
open Aeneas Aeneas.Std Result

/-! The Rust SHA-256 computes `Spec.sha256`. -/

namespace slhdsa
open Spec.SHA256

/-- Appending a slice of bytes to a vector. -/
@[local step]
theorem extend_from_slice_u8_spec (v : alloc.vec.Vec U8) (s : Slice U8)
    (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  simp only [alloc.vec.Vec.extend_from_slice, h, ↓reduceDIte]
  have hc : List.clone core.clone.CloneU8.clone s.val ⦃ l' => l'.val = s.val ∧ l'.val.length = s.val.length ⦄ :=
    List.clone_spec (by intro x _; rfl)
  step with hc as ⟨l', h1, h2⟩
  simp [h1]

theorem ofNat_shiftRight {n : Nat} (v : BitVec n) (k : Nat) :
    BitVec.ofNat 8 (v.toNat >>> k) = BitVec.setWidth 8 (v >>> k) := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem ofNat_toNat8 {n : Nat} (v : BitVec n) : BitVec.ofNat 8 v.toNat = BitVec.setWidth 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem toByte8 (v : BitVec 64) : Spec.toByte v.toNat 8 =
    [BitVec.setWidth 8 (v >>> 56), BitVec.setWidth 8 (v >>> 48), BitVec.setWidth 8 (v >>> 40),
      BitVec.setWidth 8 (v >>> 32), BitVec.setWidth 8 (v >>> 24), BitVec.setWidth 8 (v >>> 16),
      BitVec.setWidth 8 (v >>> 8), BitVec.setWidth 8 v] := by
  simp only [Spec.toByte, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons,
    List.map_nil, ofNat_shiftRight]
  simp

theorem toByte4 (v : BitVec 32) : Spec.toByte v.toNat 4 =
    [BitVec.setWidth 8 (v >>> 24), BitVec.setWidth 8 (v >>> 16), BitVec.setWidth 8 (v >>> 8),
      BitVec.setWidth 8 v] := by
  simp only [Spec.toByte, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons,
    List.map_nil, ofNat_shiftRight]
  simp

theorem pad_bytes_set (l : List U8) (k : Nat) (x : U8) :
    bytes (l.set k x) = (bytes l).set k x.bv := by
  simp [bytes, List.map_set]

theorem take_succ_set_last {α} (l : List α) (k : Nat) (x : α) (h : k < l.length) :
    (l.take (k + 1)).set k x = l.take k ++ [x] := by
  rw [← List.take_set, take_set_succ _ _ _ h]

/-- The loop of `pad` writes the big-endian bit length `bitlen` just before `len`. -/
theorem pad_loop_spec (p0 p : Array U8 128#usize) (len : Usize) (bitlen : U64) (i : Usize)
    (hlen : 8 ≤ len.val) (hl128 : len.val ≤ 128) (hi : i.val ≤ 8)
    (hinv : bytes p.val = bytes (p0.val.take (len.val - i.val)) ++
      ((List.range i.val).reverse.map fun j => BitVec.ofNat 8 (bitlen.val >>> (8 * j))) ++
      bytes (p0.val.drop len.val)) :
    sha256.pad_loop p len bitlen i ⦃ r =>
      bytes r.val = bytes (p0.val.take (len.val - 8)) ++ Spec.toByte bitlen.val 8 ++
        bytes (p0.val.drop len.val) ⦄ := by
  unfold sha256.pad_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Array U8 128#usize × Usize) => 8 - q.2.val)
    (inv := fun q => q.2.val ≤ 8 ∧ bytes q.1.val = bytes (p0.val.take (len.val - q.2.val)) ++
      ((List.range q.2.val).reverse.map fun j => BitVec.ofNat 8 (bitlen.val >>> (8 * j))) ++
      bytes (p0.val.drop len.val))
  · rintro ⟨p, i⟩ ⟨hi, hinv⟩
    simp only [sha256.pad_loop.body]
    simp only at hi hinv
    have hp0 : p0.val.length = 128 := by simp
    step*
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hA : len.val - i.val = i4.val + 1 := by scalar_tac
      have hB : len.val - i6.val = i4.val := by scalar_tac
      have e : i5.bv = BitVec.ofNat 8 (bitlen.val >>> (8 * i.val)) := by
        rw [i5_post, ← i1_post, ← i2_post, ← U64.bv_toNat, ofNat_toNat8]; simp
      rw [a_post, Array.set_val_eq, pad_bytes_set, hinv, hA, hB, i6_post, List.append_assoc,
        List.set_append_left _ _ (by simp; omega), bytes_take,
        take_succ_set_last _ _ _ (by simp; omega), ← bytes_take, e]
      simp [List.range_succ]
    · have h8 : i.val = 8 := by scalar_tac
      rw [h8] at hinv
      rw [hinv]
      simp [Spec.toByte, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  · exact ⟨hi, hinv⟩

@[local step]
theorem pad_loop_spec0 (p : Array U8 128#usize) (len : Usize) (bitlen : U64)
    (hlen : 8 ≤ len.val) (hl128 : len.val ≤ 128) :
    sha256.pad_loop p len bitlen 0#usize ⦃ r =>
      bytes r.val = bytes (p.val.take (len.val - 8)) ++ Spec.toByte bitlen.val 8 ++
        bytes (p.val.drop len.val) ⦄ :=
  pad_loop_spec p p len bitlen 0#usize hlen hl128 (by simp) (by simp)

/-- Padding of the tail `m` of a message whose first `pre` bytes (a multiple
of 64) have already been compressed. -/
def padFrom (pre : Nat) (m : Spec.Bytes) : Spec.Bytes :=
  m ++ [0x80#8] ++ List.replicate ((119 - m.length % 64) % 64) 0#8 ++ Spec.toByte (8 * (pre + m.length)) 8

theorem padFrom_zero (m : Spec.Bytes) : padFrom 0 m = pad m := by
  simp [padFrom, pad]

theorem padFrom_length (pre : Nat) (m : Spec.Bytes) : (padFrom pre m).length % 64 = 0 := by
  simp [padFrom, Spec.toByte]
  omega

/-- The hash state after compressing the blocks of `p`, starting from `st`. -/
def hashFrom (st : List Word) (p : Spec.Bytes) : List Word :=
  (List.range (p.length / 64)).foldl (fun st k => compress st (blockAt p k)) st

@[step]
theorem pad_spec (msg : Slice U8) (pre : Usize) (hm : msg.length < 64)
    (h : Room (pre.val + msg.length) 72) :
    sha256.pad msg pre ⦃ r => r.2.val = (padFrom pre.val (bytes msg.val)).length ∧
      bytes (r.1.val.take r.2.val) = padFrom pre.val (bytes msg.val) ⦄ := by
  unfold sha256.pad
  obtain ⟨h1, h2⟩ := h
  step as ⟨s, index_mut_back, hs, hs1, hback⟩
  step as ⟨s1, hs1'⟩
  step as ⟨a, ha⟩
  have hav : a.val = msg.val ++ [128#u8] ++ List.replicate (127 - msg.length) 0#u8 := by
    rw [ha, Array.set_val_eq, hback, hs1']
    have hml : msg.val.length = msg.length := rfl
    have hr : (Array.repeat 128#usize 0#u8).val = List.replicate 128 0#u8 := by
      simp [Array.repeat]
    have e : 128 - msg.length = (127 - msg.length) + 1 := by omega
    rw [hr]
    simp only [List.setSlice!, List.take_zero, List.length_replicate, List.drop_replicate,
      List.nil_append, Nat.zero_add, Nat.sub_zero, hml, show min msg.length 128 = msg.length by omega,
      List.take_of_length_le (show msg.val.length ≤ msg.length by omega)]
    rw [e, List.replicate_succ, List.set_append_right _ _ (by scalar_tac), hml]
    simp [Slice.len]
  have hl : (if msg.len < 56#usize then ok 64#usize else ok 128#usize) ⦃ len =>
      len.val = if msg.length < 56 then 64 else 128 ⦄ := by
    split <;> simp_all
  have hml : msg.val.length = msg.length := rfl
  have hpl : (padFrom pre.val (bytes msg.val)).length = if msg.length < 56 then 64 else 128 := by
    simp [padFrom, Spec.toByte]
    split <;> omega
  step with hl as ⟨len, hlen⟩
  have hl8 : 8 ≤ len.val ∧ len.val ≤ 128 := by split at hlen <;> omega
  have hlv : msg.val.length + 9 ≤ len.val := by split at hlen <;> omega
  step*
  have hb : bitlen.val = 8 * (pre.val + msg.length) := by
    rw [bitlen_post, i5_post]
    simp [i4_post]
    scalar_tac
  have hz : (119 - msg.length % 64) % 64 = len.val - 8 - (msg.length + 1) := by
    split at hlen <;> omega
  have hX : bytes (a.val.take (len.val - 8)) =
      bytes msg.val ++ [0x80#8] ++ List.replicate ((119 - msg.length % 64) % 64) 0#8 := by
    rw [hav, hz]
    have e2 : len.val - 8 - msg.val.length = (len.val - 8 - (msg.val.length + 1)) + 1 := by omega
    simp only [bytes, List.map_append, List.map_cons, List.map_replicate,
      List.append_assoc, List.singleton_append, List.take_append, e2,
      List.take_succ_cons, List.take_replicate, hml]
    rw [List.take_of_length_le (by omega), Nat.min_eq_left (by omega)]
    rfl
  have hT : (Spec.toByte bitlen.val 8).length = 8 := by simp [Spec.toByte]
  have hXl : (bytes (a.val.take (len.val - 8))).length = len.val - 8 := by simp; scalar_tac
  refine ⟨by rw [hlen, hpl], ?_⟩
  rw [bytes_take, p2_post, List.take_left' (by simp only [List.length_append, hT, hXl]; omega),
    hX, hb]
  simp only [padFrom, bytes_length]

theorem hashFrom_append64 (st : List Word) (B P : Spec.Bytes) (hB : B.length = 64) :
    hashFrom st (B ++ P) = hashFrom (compress st B) P := by
  have hl : (B ++ P).length / 64 = P.length / 64 + 1 := by simp [hB]
  simp only [hashFrom, hl, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  have h0 : blockAt (B ++ P) 0 = B := by
    simp [blockAt, hB]
  have hk : ∀ k, blockAt (B ++ P) (k + 1) = blockAt P k := by
    intro k
    simp only [blockAt]
    have : 64 * (k + 1) = B.length + 64 * k := by rw [hB]; ring
    rw [this, List.drop_append, List.drop_eq_nil_of_le (by omega)]
    simp
  simp only [h0, hk]

/-- Padding commutes with splitting off a whole first block. -/
theorem padFrom_append64 (pre : Nat) (B m : Spec.Bytes) (hB : B.length = 64) :
    padFrom pre (B ++ m) = B ++ padFrom (pre + 64) m := by
  have e1 : (119 - (64 + m.length) % 64) % 64 = (119 - m.length % 64) % 64 := by omega
  have e2 : 8 * (pre + (64 + m.length)) = 8 * (pre + 64 + m.length) := by ring
  simp [padFrom, hB, e2]

/-- The first loop of `sha256_from`: whole blocks, straight from the message. -/
theorem sha256_from_loop0_spec (msg : Slice U8) (pre : Nat) (S0 : List Word)
    (st : Array U32 8#usize) (off : Usize)
    (hmax : msg.length + 64 ≤ Usize.max) (hmod : off.val % 64 = 0) (hle : off.val ≤ msg.length)
    (hinv : hashFrom S0 (padFrom pre (bytes msg.val)) =
      hashFrom (wv st.val) (padFrom (pre + off.val) ((bytes msg.val).drop off.val))) :
    sha256.sha256_from_loop0 msg st off ⦃ r =>
      r.2.val % 64 = 0 ∧ r.2.val ≤ msg.length ∧ msg.length < r.2.val + 64 ∧
      hashFrom S0 (padFrom pre (bytes msg.val)) =
        hashFrom (wv r.1.val) (padFrom (pre + r.2.val) ((bytes msg.val).drop r.2.val)) ⦄ := by
  unfold sha256.sha256_from_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : Array U32 8#usize × Usize) => msg.length - q.2.val)
    (inv := fun q => q.2.val % 64 = 0 ∧ q.2.val ≤ msg.length ∧
      hashFrom S0 (padFrom pre (bytes msg.val)) =
        hashFrom (wv q.1.val) (padFrom (pre + q.2.val) ((bytes msg.val).drop q.2.val)))
  · rintro ⟨st, off⟩ ⟨hmod, hle, hinv⟩
    simp only [sha256.sha256_from_loop0.body]
    simp only at hmod hle hinv
    step*
    · refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have hB : (((bytes msg.val).drop off.val).take 64).length = 64 := by
        simp; scalar_tac
      have hsplit : (bytes msg.val).drop off.val =
          ((bytes msg.val).drop off.val).take 64 ++ (bytes msg.val).drop (off.val + 64) := by
        rw [← List.drop_drop, List.take_append_drop]
      rw [hinv, hsplit, padFrom_append64 _ _ _ hB, hashFrom_append64 _ _ _ hB]
      rw [st1_post, i_post, ← Nat.add_assoc]
  · exact ⟨hmod, hle, hinv⟩

theorem sha256_from_loop1_spec (p : Array U8 128#usize) (len : Usize) (S0 : List Word)
    (state : Array U32 8#usize) (off : Usize)
    (hp : len.val % 64 = 0) (hl : len.val ≤ 128) (hoff : off.val % 64 = 0) (hle : off.val ≤ len.val)
    (hinv : wv state.val = (List.range (off.val / 64)).foldl
      (fun st k => compress st (blockAt (bytes (p.val.take len.val)) k)) S0) :
    sha256.sha256_from_loop1 state p len off ⦃ r =>
      wv r.val = (List.range (len.val / 64)).foldl
        (fun st k => compress st (blockAt (bytes (p.val.take len.val)) k)) S0 ⦄ := by
  unfold sha256.sha256_from_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : Array U32 8#usize × Usize) => len.val - q.2.val)
    (inv := fun q => q.2.val % 64 = 0 ∧ q.2.val ≤ len.val ∧
      wv q.1.val = (List.range (q.2.val / 64)).foldl
        (fun st k => compress st (blockAt (bytes (p.val.take len.val)) k)) S0)
  · rintro ⟨state, off⟩ ⟨hoff, hle, hinv⟩
    simp only [sha256.sha256_from_loop1.body]
    simp only at hoff hle hinv
    have h64 : off.val = len.val ∨ off.val + 64 ≤ len.val := by omega
    step*
    · refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have e : o1.val / 64 = off.val / 64 + 1 := by scalar_tac
      rw [e, List.range_succ, List.foldl_append, ← hinv]
      have e2 : 64 * (off.val / 64) = off.val := by omega
      have e3 : off.val + 64 ≤ len.val := by scalar_tac
      simp only [List.foldl_cons, List.foldl_nil, st1_post, blockAt, e2, bytes_take,
        List.drop_take, List.take_take]
      congr 2
      all_goals first | omega | simp [s_post]
  · exact ⟨hoff, hle, hinv⟩

theorem take_set4 {α} (l : List α) (i : Nat) (a b c d : α) (h : i + 3 < l.length) :
    ((((l.set i a).set (i + 1) b).set (i + 2) c).set (i + 3) d).take (i + 4) =
      l.take i ++ [a, b, c, d] := by
  rw [show i + 4 = i + 3 + 1 from rfl, take_set_succ _ _ _ (by simpa using h),
    show i + 3 = i + 2 + 1 from rfl, take_set_succ _ _ _ (by simp; omega),
    show i + 2 = i + 1 + 1 from rfl, take_set_succ _ _ _ (by simp; omega),
    take_set_succ _ _ _ (by omega)]
  simp

/-- Big-endian serialisation of the hash state. -/
def ser (l : List Word) : Spec.Bytes := l.flatMap fun w => Spec.toByte w.toNat 4

theorem digest_loop_spec (state : Array U32 8#usize) (out : Array U8 32#usize) (i : Usize)
    (hi : i.val ≤ 8)
    (hinv : bytes (out.val.take (4 * i.val)) = ser (wv (state.val.take i.val))) :
    sha256.digest_loop state out i ⦃ r => bytes r.val = ser (wv state.val) ⦄ := by
  unfold sha256.digest_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Array U8 32#usize × Usize) => 8 - q.2.val)
    (inv := fun q => q.2.val ≤ 8 ∧
      bytes (q.1.val.take (4 * q.2.val)) = ser (wv (state.val.take q.2.val)))
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    simp only [sha256.digest_loop.body]
    simp only at hi hinv
    step*
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hl : out.val.length = 32 := by scalar_tac
      have hs : state.val.length = 8 := by scalar_tac
      have e : 4 * i12.val = 4 * i.val + 4 := by scalar_tac
      rw [e, i12_post, a_post, out3_post, out2_post, out1_post]
      simp only [Array.set_val_eq, i10_post, i8_post, i5_post, i2_post]
      rw [take_set4 _ _ _ _ _ _ (by scalar_tac)]
      rw [List.take_succ_eq_append_getElem (by scalar_tac)]
      simp only [bytes_append, hinv, wv, ser, List.map_append, List.flatMap_append,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        toByte4]
      simp [bytes, *]
    · have h8 : i.val = 8 := by scalar_tac
      have h1 : out.val.length = 32 := by scalar_tac
      have h2 : state.val.length = 8 := by scalar_tac
      rw [h8, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hinv
      exact hinv
  · exact ⟨hi, hinv⟩

@[step]
theorem digest_spec (state : Array U32 8#usize) :
    sha256.digest state ⦃ r => bytes r.val = ser (wv state.val) ⦄ := by
  unfold sha256.digest
  apply digest_loop_spec
  · simp
  · simp [ser, wv]

@[step]
theorem sha256_from_spec (state : Array U32 8#usize) (pre : Usize) (msg : Slice U8)
    (hpre : pre.val % 64 = 0) (h : Room (pre.val + msg.length) 72) :
    sha256.sha256_from state pre msg ⦃ r =>
      bytes r.val = ser (hashFrom (wv state.val) (padFrom pre.val (bytes msg.val))) ⦄ := by
  unfold sha256.sha256_from
  have hR := h
  simp only [Room] at hR
  step with sha256_from_loop0_spec msg pre.val (wv state.val) state 0#usize
    (by scalar_tac) (by simp) (by simp) (by simp) as ⟨st, off, hmod, hle, hlt, hinv⟩
  step as ⟨s, hs⟩
  step as ⟨i1, hi1⟩
  have hsv : bytes s.val = (bytes msg.val).drop off.val := by
    simp [hs, List.slice]
  have hsl : s.length = msg.length - off.val := by
    simp [Slice.length, hs, List.slice]
  step as ⟨p, len, hlen, hp⟩
  have hpl : len.val % 64 = 0 := by
    rw [hlen]; exact padFrom_length _ _
  have hl128 : len.val ≤ 128 := by
    have hs64 : s.val.length < 64 := show s.length < 64 by omega
    rw [hlen]; simp [padFrom, Spec.toByte]; omega
  step with sha256_from_loop1_spec p len (wv st.val) as ⟨st1, hst⟩
  · simp
  step as ⟨r, hr⟩
  have hpl' : (bytes (p.val.take len.val)).length = len.val := by simp; scalar_tac
  rw [hr, hst, hinv, hashFrom, ← hsv, ← hi1, ← hp, hpl']

@[step]
theorem sha256_spec (msg : Slice U8) (h : Room msg.length 72) :
    sha256.sha256 msg ⦃ r => bytes r.val = Spec.sha256 (bytes msg.val) ⦄ := by
  unfold sha256.sha256
  step with sha256_from_spec as ⟨r, hr⟩
  rw [hr, H0_eq, padFrom_zero]
  simp only [ser, hashFrom, Spec.SHA256.sha256]

theorem hmac_sha256_loop_spec (key : Slice U8) (inner outer : alloc.vec.Vec U8) (i : Usize)
    (K0 : List U8) (hK0 : K0 = key.val ++ List.replicate (64 - key.length) 0#u8)
    (hk : key.length ≤ 64) (hi : i.val ≤ 64)
    (hin : inner.val = (K0.take i.val).map (· ^^^ 54#u8))
    (hout : outer.val = (K0.take i.val).map (· ^^^ 92#u8)) :
    sha256.hmac_sha256_loop key inner outer i ⦃ r =>
      r.1.val = K0.map (· ^^^ 54#u8) ∧ r.2.val = K0.map (· ^^^ 92#u8) ⦄ := by
  have hKl : K0.length = 64 := by simp [hK0]; scalar_tac
  unfold sha256.hmac_sha256_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U8 × alloc.vec.Vec U8 × Usize) => 64 - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ 64 ∧ q.1.val = (K0.take q.2.2.val).map (· ^^^ 54#u8) ∧
      q.2.1.val = (K0.take q.2.2.val).map (· ^^^ 92#u8))
  · rintro ⟨inner, outer, i⟩ ⟨hi, hin, hout⟩
    simp only [sha256.hmac_sha256_loop.body]
    simp only at hi hin hout
    have hil : inner.val.length = i.val := by simp [hin]; omega
    have hol : outer.val.length = i.val := by simp [hout]; omega
    step*
    · have hkk : (if i < key.len then key.index_usize i else ok 0#u8) ⦃ k => k = K0[i.val]! ⦄ := by
        split
        · rename_i hlt
          step as ⟨k, hk'⟩
          have : i.val < key.val.length := by scalar_tac
          rw [hk', hK0]
          simp [List.getElem?_append_left, this]
        · rename_i hlt
          have : key.val.length ≤ i.val := by scalar_tac
          have h2 : i.val - key.val.length < 64 - key.val.length := by scalar_tac
          simp [hK0, List.getElem?_append_right, this, h2]
      step with hkk as ⟨k, hk'⟩
      step*
      have ht : K0.take i4.val = K0.take i.val ++ [k] := by
        have : i.val < K0.length := by scalar_tac
        rw [i4_post, List.take_succ_eq_append_getElem this, hk', getElem!_eq _ _ this]
      have e2 : i2 = k ^^^ 54#u8 := by scalar_tac
      have e3 : i3 = k ^^^ 92#u8 := by scalar_tac
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [ht, inner1_post, hin, e2]; simp
      · rw [ht, outer1_post, hout, e3]; simp
    · have h64 : i.val = 64 := by scalar_tac
      rw [h64, List.take_of_length_le (by omega)] at hin hout
      exact ⟨hin, hout⟩
  · exact ⟨hi, hin, hout⟩

theorem bytes_map_xor (l : List U8) (c : U8) :
    bytes (l.map (· ^^^ c)) = (bytes l).map (· ^^^ c.bv) := by
  simp [bytes]

@[step]
theorem hmac_sha256_spec (key msg : Slice U8) (hk : key.length ≤ 64) (h : Room msg.length 136) :
    sha256.hmac_sha256 key msg ⦃ r => bytes r.val = Spec.hmacSha256 (bytes key.val) (bytes msg.val) ⦄ := by
  unfold sha256.hmac_sha256
  obtain ⟨h1, h2⟩ := h
  step with hmac_sha256_loop_spec key _ _ _ (key.val ++ List.replicate (64 - key.length) 0#u8) rfl
    as ⟨inner, outer, hin, hout⟩
  · simp
  · simp
  have hil : inner.val.length = 64 := by simp [hin]; scalar_tac
  have hol : outer.val.length = 64 := by simp [hout]; scalar_tac
  step as ⟨inner1, hinner1⟩
  step as ⟨ih, hih⟩
  · simp [Room, alloc.vec.Vec.deref, hinner1, hil]; scalar_tac
  step*
  · simp [Room, alloc.vec.Vec.deref, *]; scalar_tac
  have hkl : ¬ (bytes key.val).length > 64 := by simp; scalar_tac
  rw [r_post]
  simp only [Spec.hmacSha256, hkl, ↓reduceIte]
  simp only [alloc.vec.Vec.deref] at hih ⊢
  have e1 : (0#u8 ^^^ 92#u8).bv = 92#8 := by decide
  have e2 : (0#u8 ^^^ 54#u8).bv = 54#8 := by decide
  simp [outer1_post, s1_post, hout, hih, hinner1, hin, bytes_map_xor]
  simp [bytes, e1, e2]

/-! Hashing a message whose first block is already compressed. -/

theorem pad_append64 (B m : Spec.Bytes) (hB : B.length = 64) :
    pad (B ++ m) = B ++ padFrom 64 m := by
  simp [pad, padFrom, hB]

/-- SHA-256 of `B ‖ m`, for a 64-byte first block `B`, continues from the
compression of `B`. -/
theorem sha256_prefix64 (B m : Spec.Bytes) (hB : B.length = 64) :
    Spec.sha256 (B ++ m) = ser (hashFrom (compress H0 B) (padFrom 64 m)) := by
  show ser (hashFrom H0 (pad (B ++ m))) = _
  rw [pad_append64 _ _ hB, hashFrom_append64 _ _ _ hB]

/-! Lists updated at one position. -/

theorem getElem!_set_ne' {α} [Inhabited α] (l : List α) (i j : Nat) (x : α) (h : i ≠ j) :
    (l.set i x)[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, h]

theorem getElem!_set_self' {α} [Inhabited α] (l : List α) (i : Nat) (x : α) (h : i < l.length) :
    (l.set i x)[i]! = x := by
  simp [h]

end slhdsa
