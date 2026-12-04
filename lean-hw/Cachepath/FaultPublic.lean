import Cachepath.Public
import Cachepath.FaultRust
import Cachepath.FaultShake

/-!
# Stored-value faults: the public cached signer

`Cachepath.FaultRust.sign_from_digest_stored_fault` covers the hypertree signer once a layer
`d - 2` hit has been chosen. This file adds the lookup in front of it and the message framing
around it, for both hash families. The SHAKE statements hold for any backend whose dispatch
is correct (`Closed.DispatchCorrect`).

The fault model is `StoredFault`: the top tree and every cached layer `d - 2` tree hold arbitrary
node values of the right count, and each entry's build-time root copy is still the FIPS 205 root
of the tree named by its index. `sign_cached_stored_fault` then states that the public
`sign_cached`, when its key-compatibility assertion passes, returns the FIPS 205 randomizer and
FORS signature followed, at every hypertree layer, by the FIPS 205 one-time signature of the
FIPS 205 value and a path. No one-time key signs anything other than its FIPS 205 input.
-/

open Aeneas Aeneas.Std Result slhdsa slhdsa.cache slhdsa.cache.endtoend slhdsa.cache.fault
namespace CacheopsRust.Public

/-- A cache whose stored node values are unconstrained. Only the counts and the build-time
root copies are assumed. -/
structure StoredFault {N : Usize} (c : CacheopsRust.cache.TopTreeCache N) (P : Spec.Params)
    (sk pk : Spec.Bytes) : Prop where
  top_len : c.top_tree.length = treeSize P.hp
  d2_len : ∀ e ∈ c.layer_d2.val, e.nodes.length = treeSize P.hp
  d2_copy : ∀ e ∈ c.layer_d2.val,
    bytes e.root.val = Spec.xmssNode P sk 0 P.hp pk (layerAdrs (P.d - 2) e.tree_index.val)

/-- A valid cache whose entries carry their own roots is a special case. -/
theorem StoredFault.of_valid {N : Usize} {c : CacheopsRust.cache.TopTreeCache N} {P : Spec.Params}
    {sk pk : Spec.Bytes} (hc : CacheValid c P sk pk)
    (copies : ∀ e ∈ c.layer_d2.val, e.root = e.nodes.val[e.nodes.length - 1]!) :
    StoredFault c P sk pk where
  top_len := hc.top_len
  d2_len := fun e he => (hc.d2_built e he).1
  d2_copy := fun e he => by
    obtain ⟨hlen, hbuilt⟩ := hc.d2_built e he
    have h := built_root_eq_fips (by rw [vec_deref_len]; exact hlen) hbuilt
    rw [copies e he]
    simpa [vec_deref_len, vec_deref_val] using h

/-- Whatever the stored nodes are, a tree returned by the checked lookup has the right count
and the FIPS 205 root of the requested tree in its root cell. -/
theorem faulted_lookup_d2 {N : Usize} {c : CacheopsRust.cache.TopTreeCache N} {P : Spec.Params}
    {sk pk : Spec.Bytes} (hc : StoredFault c P sk pk) (tree_d2 : U64) :
    CacheopsRust.cache.TopTreeCache.lookup_d2 c tree_d2 ⦃ r => ∀ d2, r = some d2 →
      d2.length = treeSize P.hp ∧
      bytes (d2.val[d2.length - 1]!).val =
        Spec.xmssNode P sk 0 P.hp pk (layerAdrs (P.d - 2) tree_d2.val) ⦄ := by
  have search : CacheopsRust.cache.lookup_cached_index (alloc.vec.Vec.deref c.layer_d2) tree_d2 ⦃ r =>
      match r with
      | some idx => ∃ _ : idx.val < c.layer_d2.length, c.layer_d2.val[idx.val].tree_index = tree_d2
      | none => True ⦄ := by
    unfold CacheopsRust.cache.lookup_cached_index
    apply WP.spec_mono (slhdsa.cache.lookup (toSearchSlice (alloc.vec.Vec.deref c.layer_d2)) tree_d2)
    intro r hr
    cases r with
    | none => trivial
    | some idx =>
      obtain ⟨hlt, heq⟩ := hr
      exact ⟨by simpa [toSearchSlice, Slice.length, alloc.vec.Vec.length, vec_deref_val] using hlt,
        by simpa [toSearchSlice, toSearchEntry, vec_deref_val] using heq⟩
  unfold CacheopsRust.cache.TopTreeCache.lookup_d2
  step with search as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [WP.spec_ok]
    intro d2 h
    cases h
  | some idx =>
    obtain ⟨hlt, hidx⟩ := ho
    simp only []
    step as ⟨lde, hlde⟩
    have hl : lde = c.layer_d2.val[idx.val] := by rw [hlde]
    subst hl
    have hmem : c.layer_d2.val[idx.val] ∈ c.layer_d2.val := List.getElem_mem hlt
    have hnlen := hc.d2_len _ hmem
    have hpos : 0 < c.layer_d2.val[idx.val].nodes.length := by
      rw [hnlen]; exact treeSize_pos P.hp
    apply WP.spec_mono (intact_nodes_spec _ hpos)
    intro r hr d2 eq
    subst hr
    by_cases same : c.layer_d2.val[idx.val].nodes.val[c.layer_d2.val[idx.val].nodes.length - 1]! =
        c.layer_d2.val[idx.val].root
    · rw [ite_eq_left same] at eq
      cases eq
      refine ⟨by rw [vec_deref_len]; exact hnlen, ?_⟩
      rw [vec_deref_len, vec_deref_val, same, hc.d2_copy _ hmem, hidx]
    · rw [ite_eq_right same] at eq
      cases eq

/-- The same statement for the digest-indexed lookup the public signer calls. -/
theorem faulted_layer_lookup {N : Usize} (p : CacheopsRust.params.Params) (hp : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (sk seed : Array U8 N) (digest : Slice U8)
    (hl : digest.length = p.m.val)
    (hc : StoredFault c (paramsS (toSlhParams p)) (bytes sk.val) (bytes seed.val)) :
    cache.TopTreeCache.lookup_digest_layer c p digest ⦃ hit => ∀ d2, hit = some d2 →
      d2.length = treeSize p.hp.val ∧
      bytes (d2.val[d2.length - 1]!).val =
        Spec.xmssNode (paramsS (toSlhParams p)) (bytes sk.val) 0
          (paramsS (toSlhParams p)).hp (bytes seed.val)
          (layerAdrs ((paramsS (toSlhParams p)).d - 2)
            (Spec.digestTree (paramsS (toSlhParams p)) (bytes digest.val) >>>
              (((paramsS (toSlhParams p)).d - 2) * (paramsS (toSlhParams p)).hp))) ⦄ := by
  unfold cache.TopTreeCache.lookup_digest_layer
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  split
  · simp [WP.spec_ok]
  · let* ⟨idx, hi⟩ ← layer_d2_tree_index_spec N p digest hp.valid hl
    let* ⟨hit, hh⟩ ← faulted_lookup_d2 hc idx
    have h := hh _ (by assumption)
    rw [hi] at h
    exact h

/-- The digest-indexed lookup, stated for the SHAKE parameters. -/
theorem faulted_layer_lookup_shake {N : Usize} (p : CacheopsRust.params.Params) (hp : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (sk seed : Array U8 N) (digest : Slice U8)
    (hl : digest.length = p.m.val)
    (hc : StoredFault c (Shake.params (toSlhParams p)) (bytes sk.val) (bytes seed.val)) :
    cache.TopTreeCache.lookup_digest_layer c p digest ⦃ hit => ∀ d2, hit = some d2 →
      d2.length = treeSize p.hp.val ∧
      bytes (d2.val[d2.length - 1]!).val =
        Spec.xmssNode (Shake.params (toSlhParams p)) (bytes sk.val) 0
          (Shake.params (toSlhParams p)).hp (bytes seed.val)
          (layerAdrs ((Shake.params (toSlhParams p)).d - 2)
            (Spec.digestTree (Shake.params (toSlhParams p)) (bytes digest.val) >>>
              (((Shake.params (toSlhParams p)).d - 2) * (Shake.params (toSlhParams p)).hp))) ⦄ := by
  unfold cache.TopTreeCache.lookup_digest_layer
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  split
  · simp [WP.spec_ok]
  · let* ⟨idx, hi⟩ ← layer_d2_tree_index_spec N p digest hp.valid hl
    let* ⟨hit, hh⟩ ← faulted_lookup_d2 hc idx
    have h := hh _ (by assumption)
    rw [hi] at h
    exact h

variable [backend : Closed.Backend]

private theorem flow_sha2 {N : Usize} (p : CacheopsRust.params.Params)
    (c : CacheopsRust.cache.TopTreeCache N) (m ctx sk : Slice U8) (rnd : Array U8 N)
    (hf : c.family = .Sha2)
    (hc : ¬ctx.len > 255#usize) (compat : cache.TopTreeCache.assert_compatible c p sk = ok ()) :
    cache.sign_cached p m ctx sk rnd c =
    (do let skSeed ← slhdsa.util.block N sk 0#usize
        let skPrf ← slhdsa.util.block N sk 1#usize
        let pkSeed ← slhdsa.util.block N sk 2#usize
        let pkRoot ← slhdsa.util.block N sk 3#usize
        let (r,digest) ← cache.sha2_ops.pure_digest p skPrf pkSeed pkRoot rnd ctx m
        let hit ← cache.TopTreeCache.lookup_digest_layer c p digest.deref
        let sig ← CacheopsRust.cache.sha2_ops.sign_from_digest p skSeed pkSeed r digest.deref
          c.top_tree.deref hit
        ok (some sig)) := by
  cases c with
  | mk f h d s t l cap =>
    cases f
    · simp only [cache.sign_cached, cache.TopTreeCache.sign, hc, ite_false, compat,
        Std.bind_assoc, bind_ok]
      rfl
    · simp at hf

/-- Public cached signing under stored-value faults (SHA-2 family). The returned signature is
the FIPS 205 randomizer and FORS signature, then for each hypertree layer `j` the FIPS 205
one-time signature of the FIPS 205 value for that layer (`fipsInput`) followed by a path read
from the stored trees. -/
theorem sign_cached_stored_fault {N : Usize} (p : CacheopsRust.params.Params)
    (hp : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (m ctx sk : Slice U8) (rnd : Array U8 N)
    (hf : c.family = .Sha2) (hctx : ctx.length ≤ 255) (hs : sk.length = 4 * N.val)
    (room : Room m.length (msgSlack N.val + 257))
    (compat : cache.TopTreeCache.assert_compatible c p sk = ok ())
    (hc : StoredFault c (paramsS (toSlhParams p))
      (Spec.block (paramsS (toSlhParams p)) (bytes sk.val) 0)
      (Spec.block (paramsS (toSlhParams p)) (bytes sk.val) 2)) :
    cache.sign_cached p m ctx sk rnd c ⦃ out => ∃ sig hit, out = some sig ∧
      let P := paramsS (toSlhParams p)
      let skSeed := Spec.block P (bytes sk.val) 0
      let skPrf := Spec.block P (bytes sk.val) 1
      let pkSeed := Spec.block P (bytes sk.val) 2
      let pkRoot := Spec.block P (bytes sk.val) 3
      let framed := Spec.withContext (bytes m.val) (bytes ctx.val)
      let R := Spec.PRFmsg P skPrf (bytes rnd.val) framed
      let digest := Spec.Hmsg P R pkSeed pkRoot framed
      let md := digest.take P.mdBytes
      let idxTree := Spec.digestTree P digest
      let idxLeaf := Spec.digestLeaf P digest
      let adrs := { { Spec.Adrs.zero with tree := idxTree }.setTypeAndClear
        Spec.FORS_TREE with keypair := idxLeaf }
      let sigFors := Spec.forsSign P md skSeed pkSeed adrs
      let pkFors := Spec.forsPkFromSig P sigFors md pkSeed adrs
      bytes sig.val = R ++ sigFors ++
        (List.range P.d).flatMap fun j =>
          layerOut P skSeed pkSeed (cells c.top_tree.deref) hit
            (fipsInput P skSeed pkSeed pkFors idxTree idxLeaf j) j ⦄ := by
  have long : ¬ctx.len > 255#usize := by scalar_tac
  rw [flow_sha2 p c m ctx sk rnd hf long compat]
  let* ⟨k, hk0⟩ ← block_spec
  let* ⟨prf, hk1⟩ ← block_spec
  let* ⟨seed, hk2⟩ ← block_spec
  let* ⟨root, hk3⟩ ← block_spec
  have b0 : bytes k.val = Spec.block (paramsS (toSlhParams p)) (bytes sk.val) 0 :=
    bytes_block_N _ hp _ _ _ hk0
  have b1 : bytes prf.val = Spec.block (paramsS (toSlhParams p)) (bytes sk.val) 1 :=
    bytes_block_N _ hp _ _ _ hk1
  have b2 : bytes seed.val = Spec.block (paramsS (toSlhParams p)) (bytes sk.val) 2 :=
    bytes_block_N _ hp _ _ _ hk2
  have b3 : bytes root.val = Spec.block (paramsS (toSlhParams p)) (bytes sk.val) 3 :=
    bytes_block_N _ hp _ _ _ hk3
  have hc' : StoredFault c (paramsS (toSlhParams p)) (bytes k.val) (bytes seed.val) := by
    rwa [b0, b2]
  obtain ⟨⟨r, digest⟩, erd, hr, hv, hl⟩ :=
    spec_imp_exists (sha2_digest_spec p hp prf seed root rnd ctx m hctx room)
  rw [erd, bind_ok]
  have len : digest.deref.length = p.m.val := by rw [vec_deref_length]; exact hl
  let* ⟨hit, hh⟩ ← faulted_layer_lookup p hp c k seed digest.deref len hc'
  have sig := sign_from_digest_stored_fault p hp k seed r digest.deref c.top_tree.deref hit len
    (by rw [vec_deref_length]; exact hc'.top_len) (fun d2 e => (hh d2 e).1) (fun d2 e => (hh d2 e).2)
  let* ⟨out, hout⟩ ← sig
  refine ⟨out, hit.map cells, rfl, ?_⟩
  simpa only [b0, b1, b2, b3, hr, vec_deref_val, hv] using hout

/-- Deterministic signing is the same signer with `PK.seed` as its randomness, so the same
statement holds for it. -/
theorem sign_deterministic_cached_stored_fault {N : Usize} (p : CacheopsRust.params.Params)
    (hp : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (m ctx sk : Slice U8)
    (hf : c.family = .Sha2) (hctx : ctx.length ≤ 255) (hs : sk.length = 4 * N.val)
    (room : Room m.length (msgSlack N.val + 257))
    (compat : cache.TopTreeCache.assert_compatible c p sk = ok ())
    (hc : StoredFault c (paramsS (toSlhParams p))
      (Spec.block (paramsS (toSlhParams p)) (bytes sk.val) 0)
      (Spec.block (paramsS (toSlhParams p)) (bytes sk.val) 2)) :
    cache.sign_deterministic_cached p m ctx sk c ⦃ out => ∃ sig hit, out = some sig ∧
      let P := paramsS (toSlhParams p)
      let skSeed := Spec.block P (bytes sk.val) 0
      let skPrf := Spec.block P (bytes sk.val) 1
      let pkSeed := Spec.block P (bytes sk.val) 2
      let pkRoot := Spec.block P (bytes sk.val) 3
      let framed := Spec.withContext (bytes m.val) (bytes ctx.val)
      let R := Spec.PRFmsg P skPrf pkSeed framed
      let digest := Spec.Hmsg P R pkSeed pkRoot framed
      let md := digest.take P.mdBytes
      let idxTree := Spec.digestTree P digest
      let idxLeaf := Spec.digestLeaf P digest
      let adrs := { { Spec.Adrs.zero with tree := idxTree }.setTypeAndClear
        Spec.FORS_TREE with keypair := idxLeaf }
      let sigFors := Spec.forsSign P md skSeed pkSeed adrs
      let pkFors := Spec.forsPkFromSig P sigFors md pkSeed adrs
      bytes sig.val = R ++ sigFors ++
        (List.range P.d).flatMap fun j =>
          layerOut P skSeed pkSeed (cells c.top_tree.deref) hit
            (fipsInput P skSeed pkSeed pkFors idxTree idxLeaf j) j ⦄ := by
  unfold cache.sign_deterministic_cached cache.TopTreeCache.sign_deterministic
  have long : ¬ctx.len > 255#usize := by scalar_tac
  simp only [long, ite_false]
  have get : CacheopsRust.util.block N sk 2#usize = slhdsa.util.block N sk 2#usize := rfl
  rw [get]
  let* ⟨seed, hseed⟩ ← block_spec
  have hb : bytes seed.val = Spec.block (paramsS (toSlhParams p)) (bytes sk.val) 2 :=
    bytes_block_N _ hp _ _ _ hseed
  have key := sign_cached_stored_fault p hp c m ctx sk seed hf hctx hs room compat hc
  simp only [hb] at key
  exact key

/-! ## SHAKE family -/

private theorem flow_shake {N : Usize} (p : CacheopsRust.params.Params)
    (c : CacheopsRust.cache.TopTreeCache N) (m ctx sk : Slice U8) (rnd : Array U8 N)
    (hf : c.family = .Shake)
    (hc : ¬ctx.len > 255#usize) (compat : cache.TopTreeCache.assert_compatible c p sk = ok ()) :
    cache.sign_cached p m ctx sk rnd c =
    (do let skSeed ← slhdsa.util.block N sk 0#usize
        let skPrf ← slhdsa.util.block N sk 1#usize
        let pkSeed ← slhdsa.util.block N sk 2#usize
        let pkRoot ← slhdsa.util.block N sk 3#usize
        let (r,digest) ← cache.shake_ops.pure_digest p skPrf pkSeed pkRoot rnd ctx m
        let hit ← cache.TopTreeCache.lookup_digest_layer c p digest.deref
        let sig ← Closed.cache.shake_ops.sign_from_digest p skSeed pkSeed r digest.deref
          c.top_tree.deref hit
        ok (some sig)) := by
  cases c with
  | mk f h d s t l cap =>
    cases f
    · simp at hf
    · simp only [cache.sign_cached, cache.TopTreeCache.sign, hc, ite_false, compat,
        Std.bind_assoc, bind_ok]
      rfl

/-- Public cached signing under stored-value faults (SHAKE family). The returned signature is
the FIPS 205 randomizer and FORS signature, then for each hypertree layer `j` the FIPS 205
one-time signature of the FIPS 205 value for that layer (`fipsInput`) followed by a path read
from the stored trees. -/
theorem sign_cached_stored_fault_shake {N : Usize} [Closed.DispatchCorrect backend N] (p : CacheopsRust.params.Params)
    (hp : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (m ctx sk : Slice U8) (rnd : Array U8 N)
    (hf : c.family = .Shake) (hctx : ctx.length ≤ 255) (hs : sk.length = 4 * N.val)
    (compat : cache.TopTreeCache.assert_compatible c p sk = ok ())
    (hc : StoredFault c (Shake.params (toSlhParams p))
      (Spec.block (Shake.params (toSlhParams p)) (bytes sk.val) 0)
      (Spec.block (Shake.params (toSlhParams p)) (bytes sk.val) 2)) :
    cache.sign_cached p m ctx sk rnd c ⦃ out => ∃ sig hit, out = some sig ∧
      let P := Shake.params (toSlhParams p)
      let skSeed := Spec.block P (bytes sk.val) 0
      let skPrf := Spec.block P (bytes sk.val) 1
      let pkSeed := Spec.block P (bytes sk.val) 2
      let pkRoot := Spec.block P (bytes sk.val) 3
      let framed := Spec.withContext (bytes m.val) (bytes ctx.val)
      let R := Spec.PRFmsg P skPrf (bytes rnd.val) framed
      let digest := Spec.Hmsg P R pkSeed pkRoot framed
      let md := digest.take P.mdBytes
      let idxTree := Spec.digestTree P digest
      let idxLeaf := Spec.digestLeaf P digest
      let adrs := { { Spec.Adrs.zero with tree := idxTree }.setTypeAndClear
        Spec.FORS_TREE with keypair := idxLeaf }
      let sigFors := Spec.forsSign P md skSeed pkSeed adrs
      let pkFors := Spec.forsPkFromSig P sigFors md pkSeed adrs
      bytes sig.val = R ++ sigFors ++
        (List.range P.d).flatMap fun j =>
          layerOut P skSeed pkSeed (cells c.top_tree.deref) hit
            (fipsInput P skSeed pkSeed pkFors idxTree idxLeaf j) j ⦄ := by
  have long : ¬ctx.len > 255#usize := by scalar_tac
  rw [flow_shake p c m ctx sk rnd hf long compat]
  let* ⟨k, hk0⟩ ← block_spec
  let* ⟨prf, hk1⟩ ← block_spec
  let* ⟨seed, hk2⟩ ← block_spec
  let* ⟨root, hk3⟩ ← block_spec
  have b0 : bytes k.val = Spec.block (Shake.params (toSlhParams p)) (bytes sk.val) 0 :=
    bytes_block_N _ hp _ _ _ hk0
  have b1 : bytes prf.val = Spec.block (Shake.params (toSlhParams p)) (bytes sk.val) 1 :=
    bytes_block_N _ hp _ _ _ hk1
  have b2 : bytes seed.val = Spec.block (Shake.params (toSlhParams p)) (bytes sk.val) 2 :=
    bytes_block_N _ hp _ _ _ hk2
  have b3 : bytes root.val = Spec.block (Shake.params (toSlhParams p)) (bytes sk.val) 3 :=
    bytes_block_N _ hp _ _ _ hk3
  have hc' : StoredFault c (Shake.params (toSlhParams p)) (bytes k.val) (bytes seed.val) := by
    rwa [b0, b2]
  obtain ⟨⟨r, digest⟩, erd, hr, hv, hl⟩ :=
    spec_imp_exists (shake_digest_spec p hp prf seed root rnd ctx m hctx)
  rw [erd, bind_ok]
  have len : digest.deref.length = p.m.val := by rw [vec_deref_length]; exact hl
  let* ⟨hit, hh⟩ ← faulted_layer_lookup_shake p hp c k seed digest.deref len hc'
  rw [Closed.sign_from_digest_eq p hp _ _ _ _ len]
  have sig := slhdsa.cache.fault.shake.sign_from_digest_stored_fault p hp k seed r digest.deref
    c.top_tree.deref hit len (by rw [vec_deref_length]; exact hc'.top_len)
    (fun d2 e => (hh d2 e).1) (fun d2 e => (hh d2 e).2)
  let* ⟨out, hout⟩ ← sig
  refine ⟨out, hit.map cells, rfl, ?_⟩
  simpa only [b0, b1, b2, b3, hr, vec_deref_val, hv] using hout

/-- Deterministic SHAKE signing is the same signer with `PK.seed` as its randomness, so the same
statement holds for it. -/
theorem sign_deterministic_cached_stored_fault_shake {N : Usize}
    [Closed.DispatchCorrect backend N] (p : CacheopsRust.params.Params)
    (hp : PN (toSlhParams p) N)
    (c : CacheopsRust.cache.TopTreeCache N) (m ctx sk : Slice U8)
    (hf : c.family = .Shake) (hctx : ctx.length ≤ 255) (hs : sk.length = 4 * N.val)
    (compat : cache.TopTreeCache.assert_compatible c p sk = ok ())
    (hc : StoredFault c (Shake.params (toSlhParams p))
      (Spec.block (Shake.params (toSlhParams p)) (bytes sk.val) 0)
      (Spec.block (Shake.params (toSlhParams p)) (bytes sk.val) 2)) :
    cache.sign_deterministic_cached p m ctx sk c ⦃ out => ∃ sig hit, out = some sig ∧
      let P := Shake.params (toSlhParams p)
      let skSeed := Spec.block P (bytes sk.val) 0
      let skPrf := Spec.block P (bytes sk.val) 1
      let pkSeed := Spec.block P (bytes sk.val) 2
      let pkRoot := Spec.block P (bytes sk.val) 3
      let framed := Spec.withContext (bytes m.val) (bytes ctx.val)
      let R := Spec.PRFmsg P skPrf pkSeed framed
      let digest := Spec.Hmsg P R pkSeed pkRoot framed
      let md := digest.take P.mdBytes
      let idxTree := Spec.digestTree P digest
      let idxLeaf := Spec.digestLeaf P digest
      let adrs := { { Spec.Adrs.zero with tree := idxTree }.setTypeAndClear
        Spec.FORS_TREE with keypair := idxLeaf }
      let sigFors := Spec.forsSign P md skSeed pkSeed adrs
      let pkFors := Spec.forsPkFromSig P sigFors md pkSeed adrs
      bytes sig.val = R ++ sigFors ++
        (List.range P.d).flatMap fun j =>
          layerOut P skSeed pkSeed (cells c.top_tree.deref) hit
            (fipsInput P skSeed pkSeed pkFors idxTree idxLeaf j) j ⦄ := by
  unfold cache.sign_deterministic_cached cache.TopTreeCache.sign_deterministic
  have long : ¬ctx.len > 255#usize := by scalar_tac
  simp only [long, ite_false]
  have get : CacheopsRust.util.block N sk 2#usize = slhdsa.util.block N sk 2#usize := rfl
  rw [get]
  let* ⟨seed, hseed⟩ ← block_spec
  have hb : bytes seed.val = Spec.block (Shake.params (toSlhParams p)) (bytes sk.val) 2 :=
    bytes_block_N _ hp _ _ _ hseed
  have key := sign_cached_stored_fault_shake p hp c m ctx sk seed hf hctx hs compat hc
  simp only [hb] at key
  exact key

end CacheopsRust.Public
