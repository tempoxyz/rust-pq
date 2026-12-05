import Cachepath.ShakeScalarProgram
import Cachepath.ShakeXmss
import Slhdsa.Proofs.ShakeFors

open Aeneas Aeneas.Std Result slhdsa
namespace slhdsa.CacheScalar

private theorem bind_same {α β : Type} (m : Result α) (f g : α → Result β)
    (h : ∀ x, f x = g x) : Std.bind m f = Std.bind m g := congrArg (Std.bind m) (funext h)

private abbrev Iter := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)

private def cursor (v : alloc.vec.Vec U32) (i : Usize) : Iter :=
  ⟨⟨alloc.vec.Vec.deref v, i.val⟩, i⟩

private theorem next_some (v : alloc.vec.Vec U32) (i : Usize) (h : i.val < v.length) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 ∧
      core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter U32)
          (cursor v i) = ok (some (i,v.val[i.val]), cursor v j) ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = ok v.val[i.val] := by
  obtain ⟨j,add,hj⟩ := spec_imp_exists (Usize.add_spec (x:=i) (y:=1#usize) (by scalar_tac))
  have bound : i.val < (alloc.vec.Vec.deref v).len := by simpa [Slice.length, alloc.vec.Vec.length, vec_deref_val] using h
  refine ⟨j,add,hj,?_,?_⟩
  · simp only [cursor,core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next,bound,
      ↓reduceDIte, bind_ok, uncurry, add,hj]
    simp
    exact getElem_congr_coll (i := i.val) (w := by simpa [vec_deref_val] using h) (vec_deref_val v)
  · rw [alloc.vec.Vec.index_slice_index]
    obtain ⟨x,hx,rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
    exact hx

private theorem next_none (v : alloc.vec.Vec U32) (i : Usize) (h : ¬i.val < v.length) :
    core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter U32)
      (cursor v i) = ok (none, cursor v i) := by
  have stop : ¬i.val < (alloc.vec.Vec.deref v).len := by simpa [Slice.length, alloc.vec.Vec.length, vec_deref_val] using h
  simp only [cursor,core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next,stop,
    ↓reduceDIte, bind_ok, uncurry]

private theorem at_index (v : alloc.vec.Vec U32) (i j : Usize) (h : i.val < v.length)
    (small : v.length ≤ U32.max) (hj : j.val = i.val + 1) :
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i = ok (.Ok (UScalar.cast .U32 i)) ∧
      util.u32_at (alloc.vec.Vec.deref v) i = ok v.val[i.val] ∧
      core.num.Usize.saturating_add i 1#usize = j := by
  refine ⟨try_from_u32_usize_ok i (by omega), ?_, ?_⟩
  · obtain ⟨x,hx,rfl⟩ := spec_imp_exists (u32_at_spec (alloc.vec.Vec.deref v) i
      (by simpa [Slice.length, alloc.vec.Vec.length, vec_deref_val] using h))
    rw [hx]
    simp only [vec_deref_val]
  · apply UScalar.eq_of_val_eq
    rw [usize_saturating_add_val _ _ (by scalar_tac), hj]
    rfl

private theorem usize_add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    x + y = ok (core.num.Usize.saturating_add x y) := by
  obtain ⟨z,hz,hzv⟩ := spec_imp_exists (Usize.add_spec h)
  rw [hz]; congr 1; apply UScalar.eq_of_val_eq; rw [usize_saturating_add_val _ _ h, hzv]

private theorem usize_add_comm_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    x + y = ok (core.num.Usize.saturating_add y x) := by
  rw [usize_add_ok x y h]; congr 1; apply UScalar.eq_of_val_eq
  rw [usize_saturating_add_val _ _ h, usize_saturating_add_val _ _ (by omega)]; omega

private theorem usize_mul_ok (x y : Usize) (h : x.val * y.val ≤ Usize.max) :
    x * y = ok (core.num.Usize.saturating_mul x y) := by
  obtain ⟨z,hz,hzv⟩ := spec_imp_exists (Usize.mul_spec h)
  rw [hz]; congr 1; apply UScalar.eq_of_val_eq; rw [usize_saturating_mul_val _ _ h, hzv]

private theorem u32_add_ok (x y : U32) (h : x.val + y.val ≤ U32.max) :
    x + y = ok (core.num.U32.saturating_add x y) := by
  obtain ⟨z,hz,hzv⟩ := spec_imp_exists (U32.add_spec h)
  rw [hz]; congr 1; apply UScalar.eq_of_val_eq; rw [u32_saturating_add_val _ _ h, hzv]

/-- The same rewrite where the left operand is elaborated at `UScalar .U32` rather than `U32`. -/
private theorem u32_add_ok' (x : UScalar .U32) (y : U32) (h : x.val + y.val ≤ U32.max) :
    x + y = ok (core.num.U32.saturating_add x y) := u32_add_ok x y h

private theorem u32_sub_ok (x y : U32) (h : y.val ≤ x.val) :
    x - y = ok (core.num.U32.saturating_sub x y) := by
  obtain ⟨z,hz,hzv,-⟩ := spec_imp_exists (U32.sub_spec h)
  rw [hz]; congr 1; apply UScalar.eq_of_val_eq; rw [u32_saturating_sub_val, hzv]

private theorem u32_max : U32.max = 4294967295 := by simp [U32.max, U32.numBits]

private theorem cast_u32 (i : Usize) (h : i.val ≤ U32.max) : (UScalar.cast .U32 i).val = i.val := by
  rw [u32_max] at h
  simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
  exact Nat.mod_eq_of_lt (by omega)

private theorem wots_sign_loop {N : Usize} (sk seed : Array U8 N) (a : address.Adrs)
    (digits : alloc.vec.Vec U32) (small : digits.length ≤ U32.max) (sig : alloc.vec.Vec U8) (i : Usize) :
    cache.shake_ops.wots_sign_loop (cursor digits i) sk seed a sig =
      shake.wots.wots_sign_loop sk seed a digits sig i := by
  unfold cache.shake_ops.wots_sign_loop shake.wots.wots_sign_loop
  conv_lhs => rw [loop.eq_def]
  conv_rhs => rw [loop.eq_def]
  simp only [cache.shake_ops.wots_sign_loop.body, shake.wots.wots_sign_loop.body]
  by_cases h : i.val < digits.length
  · obtain ⟨j,-,hj,step,-⟩ := next_some digits i h
    have lt : i < alloc.vec.Vec.len digits := h
    obtain ⟨tf,ua,sa⟩ := at_index digits i j h small hj
    simp only [step, lt, ↓reduceIte, uncurry, bind_ok, Std.bind_assoc, tf, result_expect_Ok, ua, sa, lift]
    repeat' (apply bind_same; intro x)
    simpa only [cache.shake_ops.wots_sign_loop, shake.wots.wots_sign_loop,
      cache.shake_ops.wots_sign_loop.body, shake.wots.wots_sign_loop.body,
      uncurry, bind_ok, Std.bind_assoc, lift] using wots_sign_loop sk seed a digits small x j
  · have stop : ¬i < alloc.vec.Vec.len digits := h
    simp only [next_none digits i h, stop, ↓reduceIte, uncurry, bind_ok]
termination_by digits.length - i.val
decreasing_by omega

private theorem wots_pk_from_sig_loop {N : Usize} (sig : Slice U8) (seed : Array U8 N)
    (a : address.Adrs) (digits : alloc.vec.Vec U32) (small : digits.length ≤ U32.max)
    (pk : shake256.Sponge) (i : Usize) :
    cache.shake_ops.wots_pk_from_sig_loop (cursor digits i) sig seed a.layer a.tree a.typ a.keypair a.word2 a.word3 pk =
      shake.wots.wots_pk_from_sig_loop sig seed a.layer a.tree a.typ a.keypair a.word2 a.word3 digits pk i := by
  unfold cache.shake_ops.wots_pk_from_sig_loop shake.wots.wots_pk_from_sig_loop
  conv_lhs => rw [loop.eq_def]
  conv_rhs => rw [loop.eq_def]
  simp only [cache.shake_ops.wots_pk_from_sig_loop.body, shake.wots.wots_pk_from_sig_loop.body]
  by_cases h : i.val < digits.length
  · obtain ⟨j,-,hj,step,-⟩ := next_some digits i h
    have lt : i < alloc.vec.Vec.len digits := h
    obtain ⟨tf,ua,sa⟩ := at_index digits i j h small hj
    simp only [step, lt, ↓reduceIte, uncurry, bind_ok, Std.bind_assoc, tf, result_expect_Ok, ua, sa, lift]
    repeat' (apply bind_same; intro x)
    simpa only [cache.shake_ops.wots_pk_from_sig_loop, shake.wots.wots_pk_from_sig_loop,
      cache.shake_ops.wots_pk_from_sig_loop.body, shake.wots.wots_pk_from_sig_loop.body,
      uncurry, bind_ok, Std.bind_assoc, lift] using wots_pk_from_sig_loop sig seed a digits small x j
  · have stop : ¬i < alloc.vec.Vec.len digits := h
    simp only [next_none digits i h, stop, ↓reduceIte, uncurry, bind_ok]
termination_by digits.length - i.val
decreasing_by omega

private theorem climb_eq {N : Usize} (node : Array U8 N) (idx : U32) (auth : Slice U8)
    (first : Usize) (height : U32) (seed : Array U8 N) (a : address.Adrs) :
    cache.shake_ops.climb node idx auth first height seed a =
      shake.xmss.climb node idx auth first height seed a :=
  cache.endtoend.shake.climb_eq node idx auth first height seed
    ⟨a.layer, a.tree, a.typ, a.keypair, a.word2, a.word3⟩

private theorem fors_pk_from_sig_loop {N : Usize} (height : U32) (ha : height.val ≤ 14) (sig : Slice U8)
    (seed : Array U8 N) (a : address.Adrs) (digits : alloc.vec.Vec U32) (hk : digits.length ≤ 35)
    (hbd : ∀ d ∈ digits.val, d.val < 2 ^ height.val) (pk : shake256.Sponge) (i : Usize) :
    cache.shake_ops.fors_pk_from_sig_loop (cursor digits i) height sig seed a.layer a.tree a.typ a.keypair a.word2 a.word3 pk =
      shake.fors.fors_pk_from_sig_loop height sig seed a.layer a.tree a.typ a.keypair a.word2 a.word3 digits pk i := by
  unfold cache.shake_ops.fors_pk_from_sig_loop shake.fors.fors_pk_from_sig_loop
  conv_lhs => rw [loop.eq_def]
  conv_rhs => rw [loop.eq_def]
  simp only [cache.shake_ops.fors_pk_from_sig_loop.body, shake.fors.fors_pk_from_sig_loop.body]
  by_cases h : i.val < digits.length
  · obtain ⟨j,-,hj,step,-⟩ := next_some digits i h
    have lt : i < alloc.vec.Vec.len digits := h
    have hmax := u32_max
    obtain ⟨tf,ua,sa⟩ := at_index digits i j h (by omega) hj
    have hsel : digits.val[i.val].val < 2 ^ height.val := hbd _ (List.getElem_mem _)
    obtain ⟨hs1,hs2⟩ := fors_shl_arith height.val i.val ha (by omega)
    have hc : (UScalar.cast .Usize height).val = height.val := by simp
    have one := usize_add_comm_ok 1#usize (UScalar.cast .Usize height) (by rw [hc]; scalar_tac)
    have hw : (core.num.Usize.saturating_add (UScalar.cast .Usize height) 1#usize).val = height.val + 1 := by
      rw [usize_saturating_add_val _ _ (by rw [hc]; scalar_tac), hc]; rfl
    have hprod : i.val * (height.val + 1) ≤ 35 * 15 := Nat.mul_le_mul (by omega) (by omega)
    have mul := usize_mul_ok i (core.num.Usize.saturating_add (UScalar.cast .Usize height) 1#usize)
      (by rw [hw]; scalar_tac)
    have hoff : (core.num.Usize.saturating_mul i
        (core.num.Usize.saturating_add (UScalar.cast .Usize height) 1#usize)).val = i.val * (height.val + 1) := by
      rw [usize_saturating_mul_val _ _ (by rw [hw]; scalar_tac), hw]
    have off := usize_add_ok (core.num.Usize.saturating_mul i
      (core.num.Usize.saturating_add (UScalar.cast .Usize height) 1#usize)) 1#usize (by rw [hoff]; scalar_tac)
    obtain ⟨sh,hsh,hshv,-⟩ := spec_imp_exists (U32.ShiftLeft_spec (UScalar.cast .U32 i) height (by scalar_tac))
    have hsh' : sh.val = i.val * 2 ^ height.val := by
      rw [hshv, cast_u32 i (by omega)]; simpa [U32.size, U32.numBits] using hs1
    have idx := u32_add_ok' sh (digits.val[i.val]'h) (by rw [hsh', hmax]; omega)
    simp only [step, lt, ↓reduceIte, uncurry, bind_ok, Std.bind_assoc, tf, result_expect_Ok, ua, sa, lift,
      one, mul, off, hsh, idx, climb_eq]
    repeat' (apply bind_same; intro x)
    simpa only [cache.shake_ops.fors_pk_from_sig_loop, shake.fors.fors_pk_from_sig_loop,
      cache.shake_ops.fors_pk_from_sig_loop.body, shake.fors.fors_pk_from_sig_loop.body,
      uncurry, bind_ok, Std.bind_assoc, lift, climb_eq, one] using
      fors_pk_from_sig_loop height ha sig seed a digits hk hbd x j
  · have stop : ¬i < alloc.vec.Vec.len digits := h
    simp only [next_none digits i h, stop, ↓reduceIte, uncurry, bind_ok]
termination_by digits.length - i.val
decreasing_by omega

private theorem fors_path {N : Usize} (sk seed : Array U8 N) (a : address.Adrs)
    (it : core.ops.range.Range U32) (height : U32) (stop : it.end = height) (ha : height.val ≤ 14)
    (idx tree : U32) (ht : tree.val < 35) (hidx : idx.val < 2 ^ height.val) (sig : alloc.vec.Vec U8) :
    cache.shake_ops.fors_sign_loop0_loop0 it height sk seed a sig idx tree =
      shake.fors.fors_sign_loop0_loop0 sk seed a height sig tree idx it.start := by
  unfold cache.shake_ops.fors_sign_loop0_loop0 shake.fors.fors_sign_loop0_loop0
  conv_lhs => rw [loop.eq_def]
  conv_rhs => rw [loop.eq_def]
  simp only [cache.shake_ops.fors_sign_loop0_loop0.body,shake.fors.fors_sign_loop0_loop0.body]
  by_cases more : it.start.val < it.end.val
  · obtain ⟨⟨o,nxt⟩,step,ho,hn,hen⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_U32_some_spec it more)
    have lt : it.start < height := by subst height; exact more
    have hj : it.start.val < height.val := lt
    have hmax := u32_max
    obtain ⟨b1,b2,-⟩ := fors_inner_arith height.val tree.val idx.val it.start.val ha ht hidx hj
    obtain ⟨r,hr,hrv,-⟩ := spec_imp_exists (U32.ShiftRight_spec idx it.start (by scalar_tac))
    have sub := u32_sub_ok height it.start (by omega)
    have hd : (core.num.U32.saturating_sub height it.start).val = height.val - it.start.val :=
      u32_saturating_sub_val _ _
    obtain ⟨e,he,hev,-⟩ := spec_imp_exists
      (U32.ShiftLeft_spec tree (core.num.U32.saturating_sub height it.start) (by rw [hd]; scalar_tac))
    have hs : (r ^^^ 1#u32).val = (idx.val / 2 ^ it.start.val) ^^^ 1 := by
      rw [UScalar.val_xor, hrv, Nat.shiftRight_eq_div_pow]; rfl
    have he' : e.val = tree.val * 2 ^ (height.val - it.start.val) := by
      rw [hev, hd]; simpa [U32.size, U32.numBits] using b1
    have add := u32_add_ok e (r ^^^ 1#u32) (by rw [he', hs, hmax]; omega)
    have inc : core.num.U32.saturating_add it.start 1#u32 = nxt.start := by
      apply UScalar.eq_of_val_eq; rw [u32_saturating_add_val _ _ (by scalar_tac), hn]; rfl
    subst o
    simp only [step, uncurry, bind_ok, lt, ↓reduceIte, Std.bind_assoc, hr, lift, sub, he, add, inc]
    repeat' (apply bind_same; intro x)
    simpa only [cache.shake_ops.fors_sign_loop0_loop0, shake.fors.fors_sign_loop0_loop0,
      cache.shake_ops.fors_sign_loop0_loop0.body, shake.fors.fors_sign_loop0_loop0.body,
      uncurry, bind_ok, Std.bind_assoc, lift] using
      fors_path sk seed a nxt height (hen.trans stop) ha idx tree ht hidx x
  · obtain ⟨⟨o,nxt⟩,step,ho,_⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_U32_none_spec it (by omega))
    have no : ¬it.start < height := by subst height; exact more
    subst o
    simp only [step,uncurry,bind_ok,no,↓reduceIte]
termination_by it.end.val-it.start.val
decreasing_by rw [hen,hn]; omega

private theorem fors_outer {N : Usize} (k height : U32) (ha : height.val ≤ 14) (hk : k.val ≤ 35)
    (sk seed : Array U8 N) (a : address.Adrs) (indices : alloc.vec.Vec U32) (len : indices.length = k.val)
    (hbd : ∀ d ∈ indices.val, d.val < 2 ^ height.val)
    (sig : alloc.vec.Vec U8) (i : U32) (u : Usize) (count : u.val = i.val) :
    cache.shake_ops.fors_sign_loop0 (cursor indices u) height sk seed a sig =
      shake.fors.fors_sign_loop0 k sk seed a height indices sig i := by
  unfold cache.shake_ops.fors_sign_loop0 shake.fors.fors_sign_loop0
  conv_lhs => rw [loop.eq_def]
  conv_rhs => rw [loop.eq_def]
  simp only [cache.shake_ops.fors_sign_loop0.body,shake.fors.fors_sign_loop0.body]
  by_cases h : u.val < indices.length
  · obtain ⟨un,-,hu,step,-⟩ := next_some indices u h
    have lt : i < k := by change i.val < k.val; omega
    have hmax := u32_max
    obtain ⟨-,ua,-⟩ := at_index indices u un h (by omega) hu
    have hsel : indices.val[u.val].val < 2 ^ height.val := hbd _ (List.getElem_mem _)
    have castI : UScalar.cast .U32 u = i := by
      apply UScalar.eq_of_val_eq; rw [cast_u32 u (by omega), count]
    have castU : UScalar.cast .Usize i = u := by apply UScalar.eq_of_val_eq; simp; scalar_tac
    obtain ⟨hs1,hs2⟩ := fors_shl_arith height.val i.val ha (by omega)
    obtain ⟨sh,hsh,hshv,-⟩ := spec_imp_exists (U32.ShiftLeft_spec i height (by scalar_tac))
    have hsh' : sh.val = i.val * 2 ^ height.val := by rw [hshv]; simpa [U32.size, U32.numBits] using hs1
    have idx := u32_add_ok sh indices.val[u.val] (by rw [hsh', hmax]; omega)
    simp only [step,uncurry,bind_ok,lt,↓reduceIte,Std.bind_assoc,castI,castU,lift,ua,hsh,idx,
      fors_path sk seed a ⟨0#u32,height⟩ height rfl ha indices.val[u.val] i (by omega) hsel]
    repeat' (apply bind_same; intro x)
    simpa only [cache.shake_ops.fors_sign_loop0, shake.fors.fors_sign_loop0,
      cache.shake_ops.fors_sign_loop0.body, shake.fors.fors_sign_loop0.body, uncurry,lift,bind_ok,
      Std.bind_assoc] using
      fors_outer k height ha hk sk seed a indices len hbd x (core.num.U32.saturating_add i 1#u32) un
        (by rw [u32_saturating_add_val _ _ (by scalar_tac), hu, count]; rfl)
  · have stop : ¬i < k := by change ¬i.val < k.val; omega
    simp only [next_none indices u h,stop,↓reduceIte,uncurry,bind_ok]
termination_by indices.length - u.val
decreasing_by omega

private theorem keygen_loop {N : Usize} (sk seed : Array U8 N) (a : address.Adrs)
    (it : core.ops.range.Range Usize) (pk : shake256.Sponge) (twice limit : Usize)
    (mul : core.num.Usize.saturating_mul 2#usize N = twice)
    (add : core.num.Usize.saturating_add twice params.LEN2 = limit)
    (small : limit.val ≤ U32.max) (stop : it.end = limit) :
    cache.shake_ops.wots_pk_gen_portable_loop it sk seed a.layer a.tree a.typ a.keypair a.word2 a.word3 pk =
      shake.wots.wots_pk_gen_loop sk seed a.layer a.tree a.typ a.keypair a.word2 a.word3 pk it.start := by
  unfold cache.shake_ops.wots_pk_gen_portable_loop shake.wots.wots_pk_gen_loop
  conv_lhs => rw [loop.eq_def]
  conv_rhs => rw [loop.eq_def]
  simp only [cache.shake_ops.wots_pk_gen_portable_loop.body, shake.wots.wots_pk_gen_loop.body]
  by_cases more : it.start.val < it.end.val
  · obtain ⟨⟨o,nxt⟩,step,ho,hn,hen⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it more)
    have lt : it.start < limit := by rw [← stop]; exact more
    have hlt : it.start.val < limit.val := lt
    have tf := try_from_u32_usize_ok it.start (by omega)
    have inc : core.num.Usize.saturating_add it.start 1#usize = nxt.start := by
      apply UScalar.eq_of_val_eq; rw [usize_saturating_add_val _ _ (by scalar_tac), hn]; rfl
    subst o
    simp only [step,uncurry,bind_ok,lift,mul,add,lt,↓reduceIte,Std.bind_assoc,tf,result_expect_Ok,inc]
    repeat' (apply bind_same; intro x)
    simpa only [cache.shake_ops.wots_pk_gen_portable_loop,shake.wots.wots_pk_gen_loop,
      cache.shake_ops.wots_pk_gen_portable_loop.body,shake.wots.wots_pk_gen_loop.body,
      lift,mul,add,uncurry,Std.bind_assoc,bind_ok] using
      keygen_loop sk seed a nxt x twice limit mul add small (hen.trans stop)
  · obtain ⟨⟨o,nxt⟩,step,ho,_⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    have no : ¬it.start < limit := by rw [← stop]; exact more
    subst o
    simp only [step,uncurry,bind_ok,lift,mul,add,no,↓reduceIte]
termination_by it.end.val - it.start.val
decreasing_by rw [hen,hn]; omega

/-- The complete scalar XMSS leaf hashes the same ordered WOTS endpoints as the portable generator. -/
theorem wots_pk_gen_eq {N : Usize} (size : N.val ≤ 32) (sk seed : Array U8 N) (a : address.Adrs) :
    cache.shake_ops.wots_pk_gen_portable sk seed a = shake.wots.wots_pk_gen sk seed a := by
  have hm : (core.num.Usize.saturating_mul 2#usize N).val = 2 * N.val :=
    usize_saturating_mul_val _ _ (by scalar_tac)
  have mul := usize_mul_ok 2#usize N (by scalar_tac)
  have add := usize_add_ok (core.num.Usize.saturating_mul 2#usize N) params.LEN2
    (by rw [hm, LEN2_eq]; scalar_tac)
  have hl : (core.num.Usize.saturating_add (core.num.Usize.saturating_mul 2#usize N) params.LEN2).val ≤
      U32.max := by
    rw [usize_saturating_add_val _ _ (by rw [hm, LEN2_eq]; scalar_tac), hm, LEN2_eq, u32_max]; simp; omega
  unfold cache.shake_ops.wots_pk_gen_portable shake.wots.wots_pk_gen
  iterate 3 (apply bind_same; intro x)
  simp only [mul,add,bind_ok]
  rw [keygen_loop sk seed a
    ⟨0#usize,core.num.Usize.saturating_add (core.num.Usize.saturating_mul 2#usize N) params.LEN2⟩ x
    (core.num.Usize.saturating_mul 2#usize N) _ rfl rfl hl rfl]

-- A detector outcome stays a hypothesis so both hardware choices remain available.
set_option linter.concreteInstances false
variable [Acceleration]

/-- Cached scalar WOTS signing returns exactly the portable signature bytes. -/
theorem wots_sign_eq {N : Usize} (p : params.Params) (hp : PN p N)
    (scalar : Acceleration.available N = ok false) (m sk seed : Array U8 N) (a : address.Adrs) :
    cache.shake_ops.wots_sign m sk seed a = shake.wots.wots_sign m sk seed a := by
  unfold cache.shake_ops.wots_sign shake.wots.wots_sign
  obtain ⟨digits,ds,_,len,_⟩ := spec_imp_exists (wots_digits_spec p hp m)
  have bound : (alloc.vec.Vec.len digits).val * N.val ≤ Usize.max := by
    change digits.length * N.val ≤ Usize.max
    have hN := hp.le32
    have hd : digits.length ≤ 67 := by omega
    have := Nat.mul_le_mul hd hN
    scalar_tac
  obtain ⟨cap,hm,_⟩ := spec_imp_exists (Usize.mul_spec (x:=alloc.vec.Vec.len digits) (y:=N) bound)
  simp only [ds, cache.shake_ops.simd.available, scalar, bind_ok, Bool.false_eq_true, ↓reduceIte, hm,
    core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  exact wots_sign_loop sk seed a digits (by have := hp.le32; scalar_tac) (alloc.vec.Vec.new U8) 0#usize

/-- Scalar WOTS recovery returns the portable root on every candidate signature. -/
theorem wots_recover_eq {N : Usize} (p : params.Params) (hp : PN p N)
    (scalar : Acceleration.available N = ok false)
    (sig : Slice U8) (m seed : Array U8 N) (a : address.Adrs) :
    cache.shake_ops.wots_pk_from_sig sig m seed a = shake.wots.wots_pk_from_sig sig m seed a := by
  unfold cache.shake_ops.wots_pk_from_sig shake.wots.wots_pk_from_sig
  obtain ⟨digits,ds,_,len,_⟩ := spec_imp_exists (wots_digits_spec p hp m)
  have small : digits.length ≤ U32.max := by have := hp.le32; scalar_tac
  simp only [ds, cache.shake_ops.simd.available, scalar, bind_ok, Bool.false_eq_true, ↓reduceIte,
    core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  iterate 3 (apply bind_same; intro x)
  rw [← wots_pk_from_sig_loop sig seed a digits small _ 0#usize]
  rfl

/-- Scalar FORS recovery returns the portable root on every candidate signature. -/
theorem fors_recover_eq {N : Usize} (scalar : Acceleration.available N = ok false)
    (p : params.Params) (hp : PN p N) (sig md : Slice U8)
    (hmd : md.length = (p.k.val * p.a.val + 7) / 8) (seed : Array U8 N) (a : address.Adrs) :
    cache.shake_ops.fors_pk_from_sig p sig md seed a = shake.fors.fors_pk_from_sig p sig md seed a := by
  unfold cache.shake_ops.fors_pk_from_sig shake.fors.fors_pk_from_sig
  let k := UScalar.cast .Usize p.k
  have hk : k.val = p.k.val := by simp [k]
  have ha : 1 ≤ p.a.val := hp.valid.a_pos
  have ha' : p.a.val ≤ 14 := hp.valid.a_le
  have hk35 : p.k.val ≤ 35 := hp.valid.k_le
  obtain ⟨indices,bd,_,len,hbd⟩ := spec_imp_exists (base_2b_spec md p.a k (by omega) (by rw [hk,hmd]; omega))
  simp only [lift, bind_ok, ← show k = UScalar.cast .Usize p.k from rfl, bd,
    cache.shake_ops.simd.available, scalar, Bool.false_eq_true, ↓reduceIte,
    core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  iterate 3 (apply bind_same; intro x)
  rw [← fors_pk_from_sig_loop p.a ha' sig seed a indices (by omega) hbd _ 0#usize]
  rfl

/-- Cached scalar FORS signing returns exactly the portable signature bytes. -/
theorem fors_sign_eq {N : Usize} (p : params.Params) (hp : PN p N)
    (scalar : Acceleration.available N = ok false) (md : Slice U8)
    (hmd : md.length = (p.k.val * p.a.val + 7) / 8) (sk seed : Array U8 N) (a : address.Adrs) :
    cache.shake_ops.fors_sign p md sk seed a = shake.fors.fors_sign p md sk seed a := by
  unfold cache.shake_ops.fors_sign shake.fors.fors_sign
  let k := UScalar.cast .Usize p.k
  have hk : k.val = p.k.val := by simp [k]
  have ha : 1 ≤ p.a.val := hp.valid.a_pos
  have ha' : p.a.val ≤ 14 := hp.valid.a_le
  have hk35 : p.k.val ≤ 35 := hp.valid.k_le
  obtain ⟨indices,bd,_,len,hbd⟩ := spec_imp_exists (base_2b_spec md p.a k (by omega) (by rw [hk,hmd]; omega))
  obtain ⟨cap,capEq,_⟩ := spec_imp_exists (fors_sig_bytes_spec p hp.valid)
  simp only [lift,bind_ok, ← show k = UScalar.cast .Usize p.k from rfl, bd,
    cache.shake_ops.simd.available, scalar, Bool.false_eq_true, ↓reduceIte,capEq,
    core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  exact fors_outer p.k p.a ha' hk35 sk seed a indices (by simpa [hk] using len) hbd (alloc.vec.Vec.new U8)
    0#u32 0#usize rfl

/-- All four scalar outcomes discharge the corresponding primitive models in serial cache assembly. -/
theorem assembly_contracts {N : Usize} (p : CacheopsRust.params.Params)
    (hp : PN (CacheopsRust.toSlhParams p) N) (scalar : Acceleration.available N = ok false)
    (msg sk seed : Array U8 N) (a : CacheopsRust.address.Adrs) (md sig : Slice U8)
    (hmd : md.length = (p.k.val * p.a.val + 7) / 8) :
    let adrs := CacheopsRust.toSlhAdrs a
    let params := CacheopsRust.toSlhParams p
    cache.shake_ops.wots_sign msg sk seed adrs = CacheopsRust.cache.shake_ops.wots_sign msg sk seed a ∧
    cache.shake_ops.wots_pk_from_sig sig msg seed adrs =
      CacheopsRust.cache.shake_ops.wots_pk_from_sig sig msg seed a ∧
    cache.shake_ops.fors_sign params md sk seed adrs = CacheopsRust.cache.shake_ops.fors_sign p md sk seed a ∧
    cache.shake_ops.fors_pk_from_sig params sig md seed adrs =
      CacheopsRust.cache.shake_ops.fors_pk_from_sig p sig md seed a :=
  ⟨wots_sign_eq _ hp scalar _ _ _ _, wots_recover_eq _ hp scalar _ _ _ _,
    fors_sign_eq _ hp scalar _ hmd _ _ _, fors_recover_eq scalar _ hp _ _ hmd _ _⟩

end slhdsa.CacheScalar
