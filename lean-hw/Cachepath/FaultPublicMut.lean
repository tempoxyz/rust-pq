import Cachepath.PublicMut
import Cachepath.FaultPublic

/-!
# Stored-value faults: the mutable cached signers

`sign_cached_mut` and `sign_deterministic_cached_mut` update the layer `d - 2` entries before
signing: a hit is moved to the front, a miss builds a tree and stores it with a copy of its
root. This file shows the fault model `StoredFault` is preserved by that update and that the
signature has the same shape as for the read-only signers.

Stored node values are unconstrained before and after the call. The builder is assumed correct
when it runs (`BuildersCorrect`), so a tree built during the call gets the FIPS 205 root as its
copy. Faults while a tree is being built are outside this model.
-/

open Aeneas Aeneas.Std Result slhdsa slhdsa.cache slhdsa.cache.endtoend slhdsa.cache.fault
namespace CacheopsRust.Public
set_option linter.concreteInstances false

/-- The per-entry part of `StoredFault`. -/
def EntryOk {N : Usize} (P : Spec.Params) (sk pk : Spec.Bytes)
    (e : CacheopsRust.cache.LayerD2Entry N) : Prop :=
  e.nodes.length = treeSize P.hp ∧
  bytes e.root.val = Spec.xmssNode P sk 0 P.hp pk (layerAdrs (P.d - 2) e.tree_index.val)

/-- A correct builder gives an entry that satisfies `EntryOk` once stored with its root. -/
theorem builds_entry_ok {N : Usize} {builder : CacheopsRust.cache.mutation.Builder N}
    {params : CacheopsRust.params.Params} {P : Spec.Params} {sk pk : Array U8 N} {key : U64}
    (h : CacheopsRust.cache.mutation.Builds builder params P sk pk key)
    (hd : params.d.val = P.d) :
    CacheopsRust.cache.mutation.BuildsGood builder params
      (EntryOk P (bytes sk.val) (bytes pk.val)) sk pk key := by
  intro layer hl
  apply WP.spec_mono (h layer (by omega))
  rintro ns ⟨hn, hb⟩
  have hpos : 0 < ns.length := by rw [hn]; exact treeSize_pos P.hp
  refine ⟨hpos, fun root hroot => ⟨hn, ?_⟩⟩
  obtain ⟨root', e, hr⟩ := spec_imp_exists
    (slhdsa.cache.root (alloc.vec.Vec.deref ns) (by rw [vec_deref_len]; exact hpos))
  have e' : CacheopsRust.cache.tree_root (alloc.vec.Vec.deref ns) = ok root' := e
  have hrr : root = (alloc.vec.Vec.deref ns).val[(alloc.vec.Vec.deref ns).length - 1]! := by
    rw [hroot] at e'
    simp only [ok.injEq] at e'
    rw [e']
    exact hr
  have hfips := built_root_eq_fips (by rw [vec_deref_len]; exact hn) hb
  show bytes root.val = _
  rw [hrr]
  simpa [vec_deref_len, vec_deref_val] using hfips

/-- The signature shape under stored-value faults: the FIPS 205 randomizer and FORS signature,
then for each hypertree layer the FIPS 205 one-time signature of the FIPS 205 value followed
by a path read from the stored trees. -/
def faultSig (P : Spec.Params) (m ctx sk rnd : Spec.Bytes)
    (top : List Spec.Bytes) (hit : Option (List Spec.Bytes)) : Spec.Bytes :=
  let skSeed := Spec.block P sk 0
  let skPrf := Spec.block P sk 1
  let pkSeed := Spec.block P sk 2
  let pkRoot := Spec.block P sk 3
  let framed := Spec.withContext m ctx
  let R := Spec.PRFmsg P skPrf rnd framed
  let digest := Spec.Hmsg P R pkSeed pkRoot framed
  let md := digest.take P.mdBytes
  let idxTree := Spec.digestTree P digest
  let idxLeaf := Spec.digestLeaf P digest
  let adrs := { { Spec.Adrs.zero with tree := idxTree }.setTypeAndClear
    Spec.FORS_TREE with keypair := idxLeaf }
  let sigFors := Spec.forsSign P md skSeed pkSeed adrs
  let pkFors := Spec.forsPkFromSig P sigFors md pkSeed adrs
  R ++ sigFors ++
    (List.range P.d).flatMap fun j =>
      layerOut P skSeed pkSeed top hit (fipsInput P skSeed pkSeed pkFors idxTree idxLeaf j) j

variable [backend : Closed.Backend]

/-- The hypertree fault theorem for whichever family the cache was created with. -/
theorem signFor_stored_fault {N : Usize} [Closed.DispatchCorrect backend N]
    (p : CacheopsRust.params.Params) (hp : PN (toSlhParams p) N)
    (f : CacheopsRust.cache.HashFamily)
    (sk_seed pk_seed r : Array U8 N) (digest : Slice U8)
    (top : Slice (Array U8 N)) (hit : Option (Slice (Array U8 N)))
    (hdig : digest.length = p.m.val)
    (htop_len : top.length = treeSize p.hp.val)
    (hh : ∀ d2, hit = some d2 → d2.length = treeSize p.hp.val ∧
      bytes (d2.val[d2.length - 1]!).val =
        Spec.xmssNode (familyParams p f) (bytes sk_seed.val) 0
          (familyParams p f).hp (bytes pk_seed.val)
          (layerAdrs ((familyParams p f).d - 2)
            (Spec.digestTree (familyParams p f) (bytes digest.val) >>>
              (((familyParams p f).d - 2) * (familyParams p f).hp)))) :
    signFor f p sk_seed pk_seed r digest top hit ⦃ sig =>
      let P := familyParams p f
      let md := (bytes digest.val).take P.mdBytes
      let idxTree := Spec.digestTree P (bytes digest.val)
      let idxLeaf := Spec.digestLeaf P (bytes digest.val)
      let adrs := { { Spec.Adrs.zero with tree := idxTree }.setTypeAndClear
        Spec.FORS_TREE with keypair := idxLeaf }
      let sigFors := Spec.forsSign P md (bytes sk_seed.val) (bytes pk_seed.val) adrs
      let pkFors := Spec.forsPkFromSig P sigFors md (bytes pk_seed.val) adrs
      bytes sig.val = bytes r.val ++ sigFors ++
        (List.range P.d).flatMap fun j =>
          layerOut P (bytes sk_seed.val) (bytes pk_seed.val) (cells top) (hit.map cells)
            (fipsInput P (bytes sk_seed.val) (bytes pk_seed.val) pkFors idxTree idxLeaf j) j ⦄ := by
  cases f
  · exact sign_from_digest_stored_fault p hp sk_seed pk_seed r digest top hit hdig htop_len
      (fun d2 e => (hh d2 e).1) (fun d2 e => (hh d2 e).2)
  · simp only [signFor]
    rw [Closed.sign_from_digest_eq p hp _ _ _ _ hdig]
    exact slhdsa.cache.fault.shake.sign_from_digest_stored_fault p hp sk_seed pk_seed r digest
      top hit hdig htop_len (fun d2 e => (hh d2 e).1) (fun d2 e => (hh d2 e).2)

/-- Mutable cached signing under stored-value faults, for both families. The updated cache
still satisfies `StoredFault` and differs from the input only in its layer `d - 2` entries;
the signature is `faultSig` on the top tree and the tree the checked lookup returned. -/
theorem sign_cached_mut_stored_fault {N : Usize} [Closed.DispatchCorrect backend N]
    [b : Builders N] (p : CacheopsRust.params.Params) (hp : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (m ctx sk : Slice U8) (rnd : Array U8 N)
    (build : BuildersCorrect (N:=N) p c.family)
    (hctx : ctx.length ≤ 255) (hs : sk.length = 4 * N.val)
    (room : c.family = .Sha2 → Room m.length (msgSlack N.val + 257))
    (compat : cache.TopTreeCache.assert_compatible c p sk = ok ())
    (hc : StoredFault c (familyParams p c.family)
      (Spec.block (familyParams p c.family) (bytes sk.val) 0)
      (Spec.block (familyParams p c.family) (bytes sk.val) 2)) :
    cache.sign_cached_mut p m ctx sk rnd c ⦃ out =>
      let P := familyParams p c.family
      StoredFault out.2 P (Spec.block P (bytes sk.val) 0) (Spec.block P (bytes sk.val) 2) ∧
      out.2 = { c with layer_d2 := out.2.layer_d2 } ∧
      ∃ sig hit, out.1 = some sig ∧
        bytes sig.val = faultSig P (bytes m.val) (bytes ctx.val) (bytes sk.val) (bytes rnd.val)
          (cells c.top_tree.deref) hit ⦄ := by
  have long : ¬ctx.len > 255#usize := by scalar_tac
  rw [← sign_mut_with_serial p c m ctx sk rnd (fun _ => compat)]
  simp only [signMutWith, long, ite_false, compat, bind_ok]
  let* ⟨k, hk0⟩ ← block_spec
  let* ⟨prf, hk1⟩ ← block_spec
  let* ⟨seed, hk2⟩ ← block_spec
  let* ⟨root, hk3⟩ ← block_spec
  have blk (v : Array U8 N) (i : Nat) (hv : v.val = (sk.val.drop (i*N.val)).take N.val) :
      bytes v.val = Spec.block (familyParams p c.family) (bytes sk.val) i := by
    cases c.family <;> exact bytes_block_N _ hp _ _ _ hv
  have b0 := blk k 0 hk0
  have b1 := blk prf 1 hk1
  have b2 := blk seed 2 hk2
  have b3 := blk root 3 hk3
  have hc' : StoredFault c (familyParams p c.family) (bytes k.val) (bytes seed.val) := by
    rwa [b0, b2]
  have dig : digestFor c.family p prf seed root rnd ctx m ⦃ rd =>
      DigestOk (familyParams p c.family) prf seed root rnd ctx m rd ⦄ := by
    cases hf : c.family
    · exact sha2_digest_spec p hp _ _ _ _ _ _ hctx (room hf)
    · exact shake_digest_spec p hp _ _ _ _ _ _ hctx
  obtain ⟨⟨r, digest⟩, erd, hr, hv, hl⟩ := spec_imp_exists dig
  rw [erd, bind_ok]
  have len : digest.deref.length = p.m.val := by
    rw [vec_deref_length]; cases hf : c.family <;> simp only [hf, familyParams] at hl <;> exact hl
  let* ⟨idx, hi⟩ ← layer_d2_tree_index_spec N p digest.deref hp.valid len
  have hd : p.d.val = (familyParams p c.family).d := by cases c.family <;> rfl
  have shift : p.hp.val < Usize.numBits := by
    have h : p.hp.val ≤ 9 := hp.valid.hp_le
    rcases System.Platform.numBits_eq with w | w <;> simp [Usize.numBits, w] <;> omega
  have post := CacheopsRust.cache.mutation.lookup_or_populate_frame b.sha2 b.shake c p
    (EntryOk (familyParams p c.family) (bytes k.val) (bytes seed.val)) k seed idx
    (fun e he => ⟨hc'.d2_len e he, hc'.d2_copy e he⟩) shift
    (fun h => builds_entry_ok (by simpa only [h] using build k seed idx) hd)
    (fun h => builds_entry_ok (by simpa only [h] using build k seed idx) hd)
  obtain ⟨⟨o, c'⟩, update, hgood, same⟩ := spec_imp_exists post
  change cache.TopTreeCache.lookup_or_populate_d2 c p k seed idx = ok (o, c') at update
  rw [update, bind_ok]
  simp only at hgood same
  have hfamily : c'.family = c.family := by rw [same]
  have htop : c'.top_tree = c.top_tree := by rw [same]
  have current : StoredFault c' (familyParams p c.family) (bytes k.val) (bytes seed.val) :=
    ⟨by rw [htop]; exact hc'.top_len, fun e he => (hgood e he).1, fun e he => (hgood e he).2⟩
  have selected : (if core.option.Option.is_some o
        then CacheopsRust.cache.TopTreeCache.lookup_d2 c' idx else ok none) ⦃ hit =>
      ∀ d2, hit = some d2 → d2.length = treeSize p.hp.val ∧
        bytes (d2.val[d2.length - 1]!).val =
          Spec.xmssNode (familyParams p c.family) (bytes k.val) 0
            (familyParams p c.family).hp (bytes seed.val)
            (layerAdrs ((familyParams p c.family).d - 2)
              (Spec.digestTree (familyParams p c.family) (bytes digest.deref.val) >>>
                (((familyParams p c.family).d - 2) * (familyParams p c.family).hp))) ⦄ := by
    split
    · apply WP.spec_mono (faulted_lookup_d2 current idx)
      intro hit hh d2 eq
      have h := hh d2 eq
      rw [hi] at h
      cases hf : c.family <;> simp only [hf, familyParams] at h ⊢ <;> exact h
    · simp [WP.spec_ok]
  obtain ⟨hit, hselect, layer⟩ := spec_imp_exists selected
  simp only [uncurry, core.option.Option.is_some] at hselect ⊢
  rw [hselect, bind_ok]
  have final := signFor_stored_fault p hp c.family k seed r digest.deref c.top_tree.deref hit len
    (by rw [vec_deref_length]; exact hc'.top_len.trans (by cases c.family <;> rfl)) layer
  rw [hfamily, htop]
  let* ⟨sig, hsig⟩ ← final
  refine ⟨?_, same, sig, hit.map cells, rfl, ?_⟩
  · rw [← b0, ← b2]; exact current
  · simpa only [faultSig, b0, b1, b2, b3, hr, vec_deref_val, hv] using hsig

/-- Deterministic mutable signing is the same signer with `PK.seed` as its randomness. -/
theorem sign_deterministic_cached_mut_stored_fault {N : Usize}
    [Closed.DispatchCorrect backend N] [b : Builders N]
    (p : CacheopsRust.params.Params) (hp : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (m ctx sk : Slice U8)
    (build : BuildersCorrect (N:=N) p c.family)
    (hctx : ctx.length ≤ 255) (hs : sk.length = 4 * N.val)
    (room : c.family = .Sha2 → Room m.length (msgSlack N.val + 257))
    (compat : cache.TopTreeCache.assert_compatible c p sk = ok ())
    (hc : StoredFault c (familyParams p c.family)
      (Spec.block (familyParams p c.family) (bytes sk.val) 0)
      (Spec.block (familyParams p c.family) (bytes sk.val) 2)) :
    cache.sign_deterministic_cached_mut p m ctx sk c ⦃ out =>
      let P := familyParams p c.family
      StoredFault out.2 P (Spec.block P (bytes sk.val) 0) (Spec.block P (bytes sk.val) 2) ∧
      out.2 = { c with layer_d2 := out.2.layer_d2 } ∧
      ∃ sig hit, out.1 = some sig ∧
        bytes sig.val = faultSig P (bytes m.val) (bytes ctx.val) (bytes sk.val)
          (Spec.block P (bytes sk.val) 2) (cells c.top_tree.deref) hit ⦄ := by
  unfold cache.sign_deterministic_cached_mut cache.TopTreeCache.sign_deterministic_mut
  have long : ¬ctx.len > 255#usize := by scalar_tac
  simp only [long, ite_false]
  have get : CacheopsRust.util.block N sk 2#usize = slhdsa.util.block N sk 2#usize := rfl
  rw [get]
  let* ⟨seed, hseed⟩ ← block_spec
  have hb : bytes seed.val = Spec.block (familyParams p c.family) (bytes sk.val) 2 := by
    cases c.family <;> exact bytes_block_N _ hp _ _ _ hseed
  have key := sign_cached_mut_stored_fault p hp c m ctx sk seed build hctx hs room compat hc
  simp only [hb] at key
  exact key

end CacheopsRust.Public
