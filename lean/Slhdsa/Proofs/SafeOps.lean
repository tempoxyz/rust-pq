import Slhdsa.Proofs.Basic
open Aeneas Aeneas.Std Result

/-! Specifications of the panic-free operations the crate uses in place of
indexing, narrowing casts and unchecked arithmetic (`clippy::indexing_slicing`,
`cast_possible_truncation`, `arithmetic_side_effects`): `util::byte_at`, `From`
widenings and saturating / wrapping / checked arithmetic. Each states the
result under the bound the old operation needed, so a proof that discharged
that bound before discharges it again. -/

namespace slhdsa

/-- `byte_at s i` is `s[i]` when `i` is in bounds. -/
@[step]
theorem byte_at_spec (s : Slice U8) (i : Usize) (h : i.val < s.length) :
    util.byte_at s i ⦃ b => b = s.val[i.val]'(by simpa [Slice.length] using h) ⦄ := by
  unfold util.byte_at
  have h' : i.val < s.val.length := by simpa [Slice.length] using h
  simp [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h', core.option.Option.expect, Result.ofOption]

@[step]
theorem lift_from_u64_u8_spec (x : U8) :
    lift (core.convert.num.FromU64U8.from x) ⦃ r => r.val = x.val ∧ r.bv = x.bv.setWidth 64 ⦄ := by
  simp [lift, core.convert.num.FromU64U8.from_val_eq]

@[step]
theorem lift_from_u32_u8_spec (x : U8) :
    lift (core.convert.num.FromU32U8.from x) ⦃ r => r.val = x.val ∧ r.bv = x.bv.setWidth 32 ⦄ := by
  simp [lift, core.convert.num.FromU32U8.from_val_eq]

theorem usize_saturating_sub_val (x y : Usize) :
    (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  have hx : x.val ≤ Usize.max := by scalar_tac
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat,
    Nat.zero_max]
  apply Nat.mod_eq_of_lt
  have := x.bv.isLt
  simp only [UScalar.val] at hx
  omega

theorem usize_saturating_add_val (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    (core.num.Usize.saturating_add x y).val = x.val + y.val := by
  have hlt : x.val + y.val < 2 ^ UScalarTy.Usize.numBits := by
    have e : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [Usize.max, Usize.numBits]
    have : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
    omega
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.max_USize_eq]
  rw [Nat.min_eq_right h]
  simp only [UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

theorem u32_saturating_sub_val (x y : U32) :
    (core.num.U32.saturating_sub x y).val = x.val - y.val := by
  have hx : x.val ≤ U32.max := by scalar_tac
  simp only [core.num.U32.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat,
    Nat.zero_max]
  apply Nat.mod_eq_of_lt
  have := x.bv.isLt
  simp only [UScalar.val] at hx
  omega

theorem u32_saturating_add_val (x y : U32) (h : x.val + y.val ≤ U32.max) :
    (core.num.U32.saturating_add x y).val = x.val + y.val := by
  have hlt : x.val + y.val < 2 ^ UScalarTy.U32.numBits := by
    have e : UScalarTy.U32.numBits = 32 := rfl
    rw [e]; have : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
    omega
  simp only [core.num.U32.saturating_add, UScalar.saturating_add]
  rw [Nat.min_eq_right (by simpa [U32.max, UScalar.max] using h)]
  simp only [UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

@[step]
theorem lift_usize_saturating_add_spec (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    lift (core.num.Usize.saturating_add x y) ⦃ r => r.val = x.val + y.val ⦄ := by
  simp only [lift, WP.spec_ok]; exact usize_saturating_add_val x y h

@[step]
theorem lift_usize_saturating_sub_spec (x y : Usize) :
    lift (core.num.Usize.saturating_sub x y) ⦃ r => r.val = x.val - y.val ⦄ := by
  simp only [lift, WP.spec_ok]; exact usize_saturating_sub_val x y

@[step]
theorem lift_u32_saturating_add_spec (x y : U32) (h : x.val + y.val ≤ U32.max) :
    lift (core.num.U32.saturating_add x y) ⦃ r => r.val = x.val + y.val ⦄ := by
  simp only [lift, WP.spec_ok]; exact u32_saturating_add_val x y h

@[step]
theorem lift_u32_saturating_sub_spec (x y : U32) :
    lift (core.num.U32.saturating_sub x y) ⦃ r => r.val = x.val - y.val ⦄ := by
  simp only [lift, WP.spec_ok]; exact u32_saturating_sub_val x y

@[step]
theorem lift_u32_wrapping_sub_spec (x y : U32) (h : y.val ≤ x.val) :
    lift (core.num.U32.wrapping_sub x y) ⦃ r => r.val = x.val - y.val ⦄ := by
  simp only [lift, WP.spec_ok, core.num.U32.wrapping_sub, UScalar.wrapping_sub, UScalar.val]
  exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

@[step]
theorem lift_u32_wrapping_shl_spec (x s : U32) (hs : s.val < 32) (h : x.val * 2 ^ s.val ≤ U32.max) :
    lift (core.num.U32.wrapping_shl x s) ⦃ r => r.val = x.val * 2 ^ s.val ⦄ := by
  have hm : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
  have h2 : x.val * 2 ^ s.val < 2 ^ 32 := by omega
  simp only [lift, WP.spec_ok, UScalar.val, core.num.U32.wrapping_shl_bv_eq, BitVec.shiftLeft_eq,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [UScalar.val] at hs h2
  rw [Nat.mod_eq_of_lt hs]
  exact Nat.mod_eq_of_lt h2

@[step]
theorem lift_u32_wrapping_mul_spec (x y : U32) (h : x.val * y.val ≤ U32.max) :
    lift (core.num.U32.wrapping_mul x y) ⦃ r => r.val = x.val * y.val ⦄ := by
  have hm : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
  simp only [lift, WP.spec_ok, core.num.U32.wrapping_mul_val_eq]
  exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)

@[step]
theorem lift_u64_wrapping_sub_spec (x y : U64) (h : y.val ≤ x.val) :
    lift (core.num.U64.wrapping_sub x y) ⦃ r => r.val = x.val - y.val ⦄ := by
  simp only [lift, WP.spec_ok, core.num.U64.wrapping_sub, UScalar.wrapping_sub, UScalar.val]
  exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

@[step]
theorem lift_u64_wrapping_shr_spec (x : U64) (s' : U32) (hs : s'.val < 64) :
    lift (core.num.U64.wrapping_shr x s') ⦃ r => r.val = x.val >>> s'.val ⦄ := by
  simp only [lift, WP.spec_ok, UScalar.val, core.num.U64.wrapping_shr_bv_eq, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight]
  simp only [UScalar.val] at hs
  rw [Nat.mod_eq_of_lt hs]

/-- `s.get(a..b)` in bounds. -/
theorem slice_get_range_some {α : Type} (s : Slice α) (a b : Usize) (h0 : a ≤ b) (h1 : b.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice α) s ⟨a, b⟩ =
      ok (some (Slice.from (s.val.slice a.val b.val) (by scalar_tac))) := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  rw [if_pos ⟨h0, h1⟩]

/-- `s.get(a..)` in bounds. -/
theorem slice_get_range_from_some {α : Type} (s : Slice α) (a : Usize) (h : a.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice α) s ⟨a⟩ =
      ok (some (s.drop a)) := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  rw [if_pos h]

/-- `s.get_mut(a..b)` in bounds. -/
theorem slice_get_mut_range_some {α : Type} (s : Slice α) (a b : Usize) (h0 : a ≤ b) (h1 : b.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s ⟨a, b⟩ =
      ok (some (Slice.from (s.val.slice a.val b.val) (by scalar_tac)), fun o =>
        match o with
        | none => s
        | some s' => if s'.length = b.val - a.val then Slice.from (s.val.setSlice! a.val s'.val) (by simp) else s) := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
  rw [if_pos ⟨h0, h1⟩]
  simp only [dite_eq_ite]
  congr 2

/-- `s.get_mut(a..b)` in bounds, as a step spec: the window, and a back function that
writes a window of the right length into place. -/
@[step]
theorem slice_get_mut_range_spec {α : Type} (s : Slice α) (a b : Usize) (h0 : a ≤ b) (h1 : b.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s ⟨a, b⟩
    ⦃ (o : Option (Slice α)) (back : Option (Slice α) → Slice α) =>
      o = some (Slice.from (s.val.slice a.val b.val) (by scalar_tac)) ∧
      ∀ s' : Slice α, s'.length = b.val - a.val →
        back (some s') = Slice.from (s.val.setSlice! a.val s'.val) (by simp) ⦄ := by
  rw [slice_get_mut_range_some s a b h0 h1]
  simp only [WP.spec_ok]
  refine ⟨rfl, fun s' hs' => ?_⟩
  simp only [hs', if_true]

/-- `u32_at s i` is `s[i]` when `i` is in bounds. -/
@[step]
theorem u32_at_spec (s : Slice U32) (i : Usize) (h : i.val < s.length) :
    util.u32_at s i ⦃ x => x = s.val[i.val]'(by simpa [Slice.length] using h) ⦄ := by
  unfold util.u32_at
  have h' : i.val < s.val.length := by simpa [Slice.length] using h
  simp [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h', core.option.Option.expect, Result.ofOption]

/-- `bytes_at s lo len` is `s[lo..lo + len]` when that range is in bounds. -/
@[step]
theorem bytes_at_spec (s : Slice U8) (lo len : Usize) (h : lo.val + len.val ≤ s.length) :
    util.bytes_at s lo len ⦃ r => r.val = s.val.slice lo.val (lo.val + len.val) ⦄ := by
  unfold util.bytes_at
  have hm : lo.val + len.val ≤ Usize.max := by scalar_tac
  have hv := usize_saturating_add_val lo len hm
  simp only [lift, bind_ok]
  rw [slice_get_range_some s lo _ (by rw [UScalar.le_equiv, hv]; omega) (by rw [hv]; exact h)]
  simp [hv, core.option.Option.expect, Result.ofOption]

/-- `s.get_mut(i)` in bounds. -/
theorem slice_get_mut_usize_some {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) s i =
      ok (some (s.val[i.val]'(by simpa [Slice.length] using h)), s.set_opt i) := by
  have h' : i.val < s.val.length := by simpa [Slice.length] using h
  simp [core.slice.Slice.get_mut, core.slice.index.SliceIndexUsizeSlice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem h']

/-- `s.set_opt i (some x)` is `s.set i x`, as lists. -/
@[simp]
theorem slice_set_opt_some_val {α : Type} (s : Slice α) (i : Usize) (x : α) :
    (s.set_opt i (some x)).val = s.val.set i.val x := by
  simp only [Slice.set_opt_val_eq]
  generalize s.val = l; generalize i.val = n
  induction l generalizing n with
  | nil => simp
  | cons hd tl ih => cases n <;> simp_all [List.set_opt]

/-- Writing back a slice that `copy_at` filled. -/
theorem from_slice_setSlice {α : Type} {n : Usize} (a : Array α n) (s' : Slice α) (l src : List α)
    (lo : Nat) (hl : l = a.val) (h : s'.val = l.setSlice! lo src) :
    (a.from_slice s').val = a.val.setSlice! lo src := by
  subst hl
  rw [Array.from_slice_val _ _ (by rw [h]; simp), h]

/-- Writing back a slice that `set_byte` changed. -/
theorem from_slice_set {α : Type} {n : Usize} (a : Array α n) (s' : Slice α) (l : List α)
    (i : Nat) (x : α) (hl : l = a.val) (h : s'.val = l.set i x) :
    (a.from_slice s').val = a.val.set i x := by
  subst hl
  rw [Array.from_slice_val _ _ (by rw [h]; simp), h]

/-- A conversion that fits succeeds. -/
theorem tryFromUScalar_ok {src : UScalarTy} (tgt : UScalarTy) (i : UScalar src)
    (h : i.val ≤ UScalar.max tgt) :
    core.num.tryFromUScalar tgt i = ok (.Ok (UScalar.cast tgt i)) := by
  simp [core.num.tryFromUScalar, h]

theorem try_from_u32_usize_ok (i : Usize) (h : i.val ≤ U32.max) :
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i = ok (.Ok (UScalar.cast .U32 i)) :=
  tryFromUScalar_ok .U32 i (by simpa using h)

theorem try_from_u8_usize_ok (i : Usize) (h : i.val ≤ U8.max) :
    core.convert.num.ptr_try_from_impls.TryFromU8Usize.try_from i = ok (.Ok (UScalar.cast .U8 i)) :=
  tryFromUScalar_ok .U8 i (by simpa using h)

theorem try_from_u32_u64_ok (i : U64) (h : i.val ≤ U32.max) :
    core.convert.num.TryFromU32U64.try_from i = ok (.Ok (UScalar.cast .U32 i)) :=
  tryFromUScalar_ok .U32 i (by simpa using h)

/-- The value of a cast that fits. -/
theorem cast_val_of_le {src : UScalarTy} (tgt : UScalarTy) (i : UScalar src)
    (h : i.val ≤ UScalar.max tgt) : (UScalar.cast tgt i).val = i.val := by
  have := UScalar.cast_inBounds_spec tgt i h
  simpa [lift] using this

/-! ## Byte conversions -/

/-- Byte `i` (little-endian) of a bit vector, as a number. -/
theorem toLEBytes_getElem_toNat {w : ℕ} (x : BitVec w) (i : ℕ) (hi : i < x.toLEBytes.length) :
    (x.toLEBytes[i]).toNat = x.toNat / 2 ^ (8 * i) % 256 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (256 : ℕ) = 2 ^ 8 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < 8
  · have h1 := BitVec.toLEBytes_getElem!_testBit x i j hj
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h1
    simp only [Option.getD_some] at h1
    have h2 : (BitVec.toNat x.toLEBytes[i]).testBit j = x.toLEBytes[i].testBit j := rfl
    rw [h2, h1, BitVec.getElem!_eq_testBit_toNat]
    simp [hj, Nat.add_comm]
  · simp only [hj, decide_false, Bool.false_and]
    apply Nat.testBit_eq_false_of_lt
    have := (x.toLEBytes[i]).isLt
    calc _ < 2 ^ 8 := this
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)

/-- Byte `k` (big-endian) of a `w`-bit vector, `w` a multiple of 8. -/
theorem toBEBytes_getElem_toNat {w : ℕ} (x : BitVec w) (k : ℕ) (hk : k < x.toBEBytes.length) :
    (x.toBEBytes[k]).toNat = x.toNat / 2 ^ (8 * ((w + 7) / 8 - 1 - k)) % 256 := by
  have hl := BitVec.toLEBytes_length x
  have hb := BitVec.toBEBytes_length x
  simp only [BitVec.toBEBytes, List.getElem_reverse]
  rw [toLEBytes_getElem_toNat]
  congr 3
  omega

theorem fromLEBytes_toNat (l : List Byte) :
    (BitVec.fromLEBytes l).toNat = l.foldr (fun b acc => b.toNat + 256 * acc) 0 := by
  induction l with
  | nil => simp [BitVec.fromLEBytes]
  | cons b l ih =>
    simp only [BitVec.fromLEBytes] at *
    have hb : b.toNat < 2 ^ 8 := b.isLt
    have hc : (BitVec.fromLEBytes l).toNat < 2 ^ (8 * l.length) := (BitVec.fromLEBytes l).isLt
    have hW : 2 ^ (8 * (b :: l).length) = 2 ^ (8 * l.length) * 2 ^ 8 := by
      simp [List.length_cons, Nat.mul_add, Nat.pow_add]
    have h8 : 2 ^ 8 ≤ 2 ^ (8 * (b :: l).length) := by rw [hW]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have f1 : b.toNat % 2 ^ (8 * (b :: l).length) = b.toNat := Nat.mod_eq_of_lt (by omega)
    have f2 : (BitVec.fromLEBytes l).toNat % 2 ^ (8 * (b :: l).length) = (BitVec.fromLEBytes l).toNat :=
      Nat.mod_eq_of_lt (by rw [hW]; exact lt_of_lt_of_le hc (Nat.le_mul_of_pos_right _ (by norm_num)))
    have f3 : (BitVec.fromLEBytes l).toNat <<< 8 % 2 ^ (8 * (b :: l).length) =
        (BitVec.fromLEBytes l).toNat <<< 8 :=
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq, hW]; exact Nat.mul_lt_mul_of_pos_right hc (by norm_num))
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, f2, f3, f1,
      Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq, List.foldr_cons, ← ih]
    ring

/-- The first little-endian byte is the low byte. -/
theorem toLEBytes_getElem_zero {w : ℕ} (x : BitVec w) (h : 0 < x.toLEBytes.length) :
    x.toLEBytes[0] = x.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [toLEBytes_getElem_toNat]
  simp [BitVec.toNat_setWidth]

/-- Byte `k` (big-endian) of a `w`-bit vector, as a shift of its value. -/
theorem toBEBytes_getElem_ofNat {w : ℕ} (x : BitVec w) (k : ℕ) (hk : k < x.toBEBytes.length) :
    x.toBEBytes[k] = BitVec.ofNat 8 (x.toNat >>> (8 * ((w + 7) / 8 - 1 - k))) := by
  apply BitVec.eq_of_toNat_eq
  rw [toBEBytes_getElem_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

theorem u64_be_byte (x : U64) (k : ℕ) (hk : k < 8) :
    ((core.num.U64.to_be_bytes x).val[k]!).val = x.val / 2 ^ (8 * (7 - k)) % 256 := by
  have hl : x.bv.toBEBytes.length = 8 := by simp [BitVec.toBEBytes_length]
  simp only [core.num.U64.to_be_bytes, Array.from_val]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
  simp only [Option.map_some, Option.getD_some, UScalar.val]
  rw [toBEBytes_getElem_toNat]

theorem u32_be_byte (x : U32) (k : ℕ) (hk : k < 4) :
    ((core.num.U32.to_be_bytes x).val[k]!).val = x.val / 2 ^ (8 * (3 - k)) % 256 := by
  have hl : x.bv.toBEBytes.length = 4 := by simp [BitVec.toBEBytes_length]
  simp only [core.num.U32.to_be_bytes, Array.from_val]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
  simp only [Option.map_some, Option.getD_some, UScalar.val]
  rw [toBEBytes_getElem_toNat]

/-- `u64::to_be_bytes` as the specification's big-endian encoding. -/
theorem u64_to_be_bytes_bytes (x : U64) :
    bytes (core.num.U64.to_be_bytes x).val = Spec.toByte x.val 8 := by
  apply List.ext_getElem
  · simp [bytes, Spec.toByte]
  · intro k h1 h2
    have hk : k < 8 := by simpa [Spec.toByte] using h2
    have hl : k < (core.num.U64.to_be_bytes x).val.length := by simpa [bytes] using h1
    simp only [bytes, List.getElem_map, Spec.toByte, List.getElem_range]
    rw [← getElem!_eq _ _ hl]
    apply BitVec.eq_of_toNat_eq
    show ((core.num.U64.to_be_bytes x).val[k]!).val = _
    rw [u64_be_byte x k hk, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      show 8 - 1 - k = 7 - k by omega]

theorem u128_be_byte (x : U128) (k : ℕ) (hk : k < 16) :
    ((core.num.U128.to_be_bytes x).val[k]!).val = x.val / 2 ^ (8 * (15 - k)) % 256 := by
  have hl : x.bv.toBEBytes.length = 16 := by simp [BitVec.toBEBytes_length]
  simp only [core.num.U128.to_be_bytes, Array.from_val]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
  simp only [Option.map_some, Option.getD_some, UScalar.val]
  rw [toBEBytes_getElem_toNat]

/-- `u128::to_be_bytes` as the specification's big-endian encoding. -/
theorem u128_to_be_bytes_bytes (x : U128) :
    bytes (core.num.U128.to_be_bytes x).val = Spec.toByte x.val 16 := by
  apply List.ext_getElem
  · simp [bytes, Spec.toByte]
  · intro k h1 h2
    have hk : k < 16 := by simpa [Spec.toByte] using h2
    have hl : k < (core.num.U128.to_be_bytes x).val.length := by simpa [bytes] using h1
    simp only [bytes, List.getElem_map, Spec.toByte, List.getElem_range]
    rw [← getElem!_eq _ _ hl]
    apply BitVec.eq_of_toNat_eq
    show ((core.num.U128.to_be_bytes x).val[k]!).val = _
    rw [u128_be_byte x k hk, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      show 16 - 1 - k = 15 - k by omega]

/-- `u32::to_be_bytes` as the specification's big-endian encoding. -/
theorem u32_to_be_bytes_bytes (x : U32) :
    bytes (core.num.U32.to_be_bytes x).val = Spec.toByte x.val 4 := by
  apply List.ext_getElem
  · simp [bytes, Spec.toByte]
  · intro k h1 h2
    have hk : k < 4 := by simpa [Spec.toByte] using h2
    have hl : k < (core.num.U32.to_be_bytes x).val.length := by simpa [bytes] using h1
    simp only [bytes, List.getElem_map, Spec.toByte, List.getElem_range]
    rw [← getElem!_eq _ _ hl]
    apply BitVec.eq_of_toNat_eq
    show ((core.num.U32.to_be_bytes x).val[k]!).val = _
    rw [u32_be_byte x k hk, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      show 4 - 1 - k = 3 - k by omega]

theorem take_setSlice! {α} (l s : List α) (i : Nat) (h : i + s.length ≤ l.length) :
    (l.setSlice! i s).take (i + s.length) = l.take i ++ s := by
  have hi : (l.take i).length = i := by simp; omega
  have hs : s.length ≤ l.length - i := by omega
  have h1 : (List.take i l).length ≤ i + s.length := by omega
  have hm : min i l.length = i := by omega
  simp [List.setSlice!, List.take_append, Nat.min_eq_left hs, List.take_of_length_le h1, hm]

theorem u32_from_be_bytes_val' (a : Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).val =
      ((a.val.map U8.bv).reverse).foldr (fun b acc => b.toNat + 256 * acc) 0 := by
  simp only [core.num.U32.from_be_bytes, UScalar.val, BitVec.fromBEBytes, BitVec.toNat_cast,
    fromLEBytes_toNat]

theorem u32_from_be_bytes_val (b0 b1 b2 b3 : U8) (h) :
    (core.num.U32.from_be_bytes (Array.make 4#usize [b0, b1, b2, b3] h)).val =
      b0.val * 2 ^ 24 + b1.val * 2 ^ 16 + b2.val * 2 ^ 8 + b3.val := by
  rw [u32_from_be_bytes_val']
  have : (Array.make 4#usize [b0, b1, b2, b3] h).val = [b0, b1, b2, b3] := rfl
  rw [this]
  simp only [List.map, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.foldr, U8.bv, UScalar.val]
  ring

/-- `u32::from_be_bytes` as the concatenation of its bytes. -/
theorem u32_from_be_bytes_bv (a : Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).bv =
      a.val[0]!.bv ++ a.val[1]!.bv ++ a.val[2]!.bv ++ a.val[3]!.bv := by
  have hl : a.val.length = 4 := by simp
  rcases hv : a.val with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> rw [hv] at hl <;> simp at hl
  have ha : a = Array.make 4#usize [b0, b1, b2, b3] (by simp) :=
    Aeneas.Std.Array.ext _ _ (by rw [hv, Aeneas.Std.Array.make_val])
  rw [ha]
  apply BitVec.eq_of_toNat_eq
  have h := u32_from_be_bytes_val b0 b1 b2 b3 (by simp)
  simp only [UScalar.val] at h
  rw [h]
  simp only [BitVec.toNat_append_eq_mul_add, List.getElem!_cons_zero, List.getElem!_cons_succ]
  simp only [U8.bv]
  ring

theorem u64_from_be_bytes_val (b0 b1 b2 b3 b4 b5 b6 b7 : U8) (h) :
    (core.num.U64.from_be_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7] h)).val =
      b0.val * 2 ^ 56 + b1.val * 2 ^ 48 + b2.val * 2 ^ 40 + b3.val * 2 ^ 32 +
      b4.val * 2 ^ 24 + b5.val * 2 ^ 16 + b6.val * 2 ^ 8 + b7.val := by
  simp only [core.num.U64.from_be_bytes, UScalar.val, BitVec.fromBEBytes, BitVec.toNat_cast,
    fromLEBytes_toNat]
  have : (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7] h).val = [b0, b1, b2, b3, b4, b5, b6, b7] := rfl
  rw [this]
  simp only [List.map, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.foldr, U8.bv, UScalar.val]
  ring

/-- `u64::from_be_bytes` as the concatenation of its bytes. -/
theorem u64_from_be_bytes_bv (a : Array U8 8#usize) :
    (core.num.U64.from_be_bytes a).bv =
      a.val[0]!.bv ++ a.val[1]!.bv ++ a.val[2]!.bv ++ a.val[3]!.bv ++
      a.val[4]!.bv ++ a.val[5]!.bv ++ a.val[6]!.bv ++ a.val[7]!.bv := by
  have hl : a.val.length = 8 := by simp
  rcases hv : a.val with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    rw [hv] at hl <;> simp at hl
  have ha : a = Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7] (by simp) :=
    Aeneas.Std.Array.ext _ _ (by rw [hv, Aeneas.Std.Array.make_val])
  rw [ha]
  apply BitVec.eq_of_toNat_eq
  have h := u64_from_be_bytes_val b0 b1 b2 b3 b4 b5 b6 b7 (by simp)
  simp only [UScalar.val] at h
  rw [h]
  simp only [BitVec.toNat_append_eq_mul_add, List.getElem!_cons_zero, List.getElem!_cons_succ]
  simp only [U8.bv]
  ring

/-! ## Saturating multiplication and fallible narrowing -/

theorem usize_saturating_mul_val (x y : Usize) (h : x.val * y.val ≤ Usize.max) :
    (core.num.Usize.saturating_mul x y).val = x.val * y.val := by
  simp only [core.num.Usize.saturating_mul, UScalar.saturating_mul_val, UScalar.max_USize_eq]
  exact Nat.min_eq_right h

@[step]
theorem lift_usize_saturating_mul_spec (x y : Usize) (h : x.val * y.val ≤ Usize.max) :
    lift (core.num.Usize.saturating_mul x y) ⦃ r => r.val = x.val * y.val ⦄ := by
  simp only [lift, WP.spec_ok]; exact usize_saturating_mul_val x y h

/-- `r.unwrap_or(d)` once `r` is known to be `Ok y`. -/
@[simp]
theorem unwrap_or_Ok {α ε : Type} (y d : α) :
    core.result.Result.unwrap_or (.Ok y : core.result.Result α ε) d = y := rfl

/-- `Result::expect` on `Ok`. -/
@[simp]
theorem result_expect_Ok {α ε : Type} (inst : core.fmt.Debug ε) (y : α) (m : Str) :
    core.result.Result.expect inst (.Ok y : core.result.Result α ε) m = ok y := rfl

/-- `u64_at s i` is `s[i]` when `i` is in bounds. -/
@[step]
theorem u64_at_spec (s : Slice U64) (i : Usize) (h : i.val < s.length) :
    util.u64_at s i ⦃ x => x = s.val[i.val]'(by simpa [Slice.length] using h) ⦄ := by
  unfold util.u64_at
  have h' : i.val < s.val.length := by simpa [Slice.length] using h
  simp [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h', core.option.Option.expect, Result.ofOption]

/-- `node_at s i` is `s[i]` when `i` is in bounds. -/
@[step]
theorem node_at_spec {N : Usize} (s : Slice (Array U8 N)) (i : Usize) (h : i.val < s.length) :
    util.node_at s i ⦃ x => x = s.val[i.val]'(by simpa [Slice.length] using h) ⦄ := by
  unfold util.node_at
  have h' : i.val < s.val.length := by simpa [Slice.length] using h
  simp [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h', core.option.Option.expect, Result.ofOption]

/-- `set_byte dst i v` is `dst[i] = v` when `i` is in bounds. -/
@[step]
theorem set_byte_spec (dst : Slice U8) (i : Usize) (v : U8) (h : i.val < dst.length) :
    util.set_byte dst i v ⦃ r => r.val = dst.val.set i.val v ∧ r.length = dst.length ⦄ := by
  unfold util.set_byte
  have hc : i < Slice.len dst := by scalar_tac
  simp only [massert, hc, decide_true, ↓reduceIte, bind_ok]
  rw [slice_get_mut_usize_some dst i h]
  simp [Slice.length]
  rw [← Slice.set_opt_val_eq]
  exact slice_set_opt_some_val dst i v

/-- `copy_at dst lo src` writes `src` at offset `lo` when it fits. -/
@[step]
theorem copy_at_spec (dst : Slice U8) (lo : Usize) (src : Slice U8)
    (h : lo.val + src.length ≤ dst.length) :
    util.copy_at dst lo src ⦃ r => r.val = dst.val.setSlice! lo.val src.val ∧ r.length = dst.length ⦄ := by
  unfold util.copy_at
  have hs : dst.length ≤ Usize.max := by scalar_tac
  have hv := usize_saturating_add_val lo (Slice.len src) (by scalar_tac)
  have hc : core.num.Usize.saturating_add lo (Slice.len src) ≤ Slice.len dst := by
    rw [UScalar.le_equiv, hv]; simpa using h
  simp only [lift, bind_ok, massert, hc, decide_true, ↓reduceIte]
  rw [slice_get_mut_range_some dst _ _ (by rw [UScalar.le_equiv, hv]; simp) (by rw [hv]; simpa using h)]
  simp only [bind_ok]
  have hl : (Slice.from (dst.val.slice lo.val (core.num.Usize.saturating_add lo (Slice.len src)).val)
      (by scalar_tac)).length = src.length := by
    simp [Slice.length, List.slice, hv]; simp only [Slice.length] at h; omega
  let* ⟨ d1, d1_post ⟩ ← core.slice.Slice.copy_from_slice.step_spec
  have hd1 : d1.length = (core.num.Usize.saturating_add lo (Slice.len src)).val - lo.val := by
    rw [d1_post]; simp [Slice.length, hv]
  simp only [hd1, if_true, Slice.from_val]
  refine ⟨by rw [d1_post], ?_⟩
  simp [Slice.length]

/-- `array_at N s lo` is `s[lo..lo + N]` when that range is in bounds. -/
@[step]
theorem array_at_spec (N : Usize) (s : Slice U8) (lo : Usize) (h : lo.val + N.val ≤ s.length) :
    util.array_at N s lo ⦃ r => r.val = s.val.slice lo.val (lo.val + N.val) ⦄ := by
  unfold util.array_at
  have hs : s.length ≤ Usize.max := by scalar_tac
  have hv := usize_saturating_add_val lo N (by omega)
  simp only [lift, bind_ok, Array.to_slice_mut]
  rw [slice_get_range_some s lo _ (by rw [UScalar.le_equiv, hv]; omega) (by rw [hv]; exact h)]
  simp only [bind_ok, core.option.Option.expect, Result.ofOption]
  have hlen : (Array.repeat N 0#u8).to_slice.length =
      (Slice.from (s.val.slice lo.val (core.num.Usize.saturating_add lo N).val) (by scalar_tac) : Slice U8).length := by
    simp [Slice.length, Array.repeat_val, List.slice, hv]; simp only [Slice.length] at h; omega
  step*
  subst_vars
  rw [Array.from_slice_val _ _ (by simpa using hlen.symm)]
  simp [hv]


/-- `a.get_mut(j)` in bounds, through `to_slice_mut`. -/
theorem array_get_mut_usize {α : Type} {n : Usize} (a : Array α n) (j : Usize) (h : j.val < n.val) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) a.to_slice j =
      ok (some (a.val[j.val]'(by scalar_tac)), a.to_slice.set_opt j) :=
  by rw [slice_get_mut_usize_some a.to_slice j (by simp [Slice.length, Array.to_slice]; scalar_tac)]
     simp [Array.to_slice]

/-- Writing back one element through `to_slice_mut`. -/
@[simp]
theorem array_from_slice_set_opt {α : Type} {n : Usize} (a : Array α n) (j : Usize) (x : α) :
    a.from_slice (a.to_slice.set_opt j (some x)) = a.set j x := by
  apply Std.Array.ext
  rw [Array.from_slice_val _ _ (by simp [Array.to_slice]), slice_set_opt_some_val]
  simp [Array.to_slice]

/-- `a.get_mut(0..n)` in bounds, through `to_slice_mut`. -/
theorem array_get_mut_range0 {α : Type} {m : Usize} (a : Array α m) (n : Usize) (h : n.val ≤ m.val) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice α) a.to_slice ⟨0#usize, n⟩ =
      ok (some (Slice.from (a.val.take n.val) (by scalar_tac)), fun o =>
        match o with
        | none => a.to_slice
        | some s' => if s'.length = n.val then Slice.from (a.val.setSlice! 0 s'.val) (by simp; scalar_tac)
          else a.to_slice) := by
  rw [slice_get_mut_range_some _ _ _ (by scalar_tac) (by simp [Slice.length, Array.to_slice]; omega)]
  simp [Array.to_slice, List.slice]

/-- Writing back a prefix of the right length through `to_slice_mut`. -/
theorem array_from_slice_prefix {α : Type} {m : Usize} (a : Array α m) (s' : Slice α) (n : Nat)
    (h : s'.length = n) :
    (a.from_slice (if s'.length = n then Slice.from (a.val.setSlice! 0 s'.val) (by simp; scalar_tac)
      else a.to_slice)).val = a.val.setSlice! 0 s'.val := by
  rw [if_pos h, Array.from_slice_val _ _ (by simp)]
  exact Slice.from_val _ _

/-- Writing back one element of a slice that holds the array's elements. -/
theorem array_from_slice_set_opt' {α : Type} {n : Usize} (a : Array α n) (s : Slice α) (hs : s.val = a.val)
    (j : Usize) (x : α) : a.from_slice (s.set_opt j (some x)) = a.set j x := by
  apply Std.Array.ext
  rw [Array.from_slice_val _ _ (by simp [hs]), slice_set_opt_some_val, hs]
  simp

end slhdsa
