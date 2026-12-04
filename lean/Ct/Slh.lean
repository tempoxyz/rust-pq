import Ct.Fors

/-!
# Constant time: `ht.rs`, `slh.rs`, `api.rs` (the relational lemmas)

(Adapted from the single-set tree's `lean/Ct/Slh.lean`: the generic functions take the hash length
`N`, the parameter set `p` and the keys as slices, so the lemmas relate runs with the same `N`,
`p` and the same key and buffer *lengths*.)

* Key generation (`slh_keygen_internal`, `api.keygen`) and `api.public_key`: no argument
  reaches the trace except through the (public) lengths of the buffers.
* The small helpers of signing (`digest_tree`, `digest_leaf`, `with_context`): only lengths.
* One layer of the hypertree signer (`ht_sign_loop.body`): given the message it signs (public:
  it is a root the verifier recomputes), the trace does not depend on the seeds.
* Verification: all inputs are public; `Rel.refl` (the same run twice).
-/

open Aeneas Aeneas.Std Ct

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Ct.Slh

open slhdsa_leak

set_option maxHeartbeats 1000000 in
@[ct_rel] theorem slh_keygen_internal {N : Usize} (p : slhdsa.params.Params)
    (sk sk' prf prf' ps ps' : Array U8 N) (skb skb' pkb pkb' : Slice U8)
    (hs : skb.length = skb'.length) (hp : pkb.length = pkb'.length) :
    Rel (slh.slh_keygen_internal p sk prf ps skb pkb) (slh.slh_keygen_internal p sk' prf' ps' skb' pkb')
      (fun a b => a.1.length = b.1.length ∧ a.2.length = b.2.length) := by
  unfold slh.slh_keygen_internal
  ct_steps
  all_goals ct_side

set_option maxHeartbeats 1000000 in
@[ct_rel] theorem keygen (N : Usize) (p : slhdsa.params.Params) (seeds seeds' sk sk' pk pk' : Slice U8)
    (h1 : seeds.length = seeds'.length) (h2 : sk.length = sk'.length) (h3 : pk.length = pk'.length) :
    Rel (api.keygen N p seeds sk pk) (api.keygen N p seeds' sk' pk')
      (fun a b => a.1.length = b.1.length ∧ a.2.length = b.2.length) := by
  unfold api.keygen
  ct_steps
  all_goals ct_side

set_option maxHeartbeats 1000000 in
@[ct_rel] theorem public_key (N : Usize) (sk sk' pk pk' : Slice U8) (h1 : sk.length = sk'.length)
    (h2 : pk.length = pk'.length) :
    Rel (api.public_key N sk pk) (api.public_key N sk' pk') (fun a b => a.length = b.length) := by
  unfold api.public_key
  ct_steps
  all_goals ct_side

@[ct_rel] theorem digest_tree (p : slhdsa.params.Params) (d d' : Slice U8) (h : d.length = d'.length) :
    Rel (slh.digest_tree p d) (slh.digest_tree p d') (fun _ _ => True) := by
  unfold slh.digest_tree
  ct_steps
  all_goals (ct_facts; simp_all)

@[ct_rel] theorem digest_leaf (p : slhdsa.params.Params) (d d' : Slice U8) (h : d.length = d'.length) :
    Rel (slh.digest_leaf p d) (slh.digest_leaf p d') (fun _ _ => True) := by
  unfold slh.digest_leaf
  ct_steps
  all_goals (ct_facts; simp_all)

@[ct_rel] theorem with_context (m m' ctx ctx' : Slice U8) (hm : m.length = m'.length)
    (hc : ctx.length = ctx'.length) :
    Rel (slh.with_context m ctx) (slh.with_context m' ctx') (fun p q => p.length = q.length) := by
  unfold slh.with_context
  simp only [(Ct.Facts.slice_len_congr hc).symm]
  ct_steps
  all_goals (ct_facts; simp_all)


/-! ## The `PRF_msg` stream (`hash.PrfMsg`)

The key and the randomness are secret: the trace depends only on the fill and block counts of the
inner streams (`PrfPub`), which depend only on lengths. (Proved here from the stream lemmas of
`Ct.Sha256` / `Ct.Sha512`; can move to `Ct/Hash.lean`.) -/

namespace Temp

/-- The public part of a `PRF_msg` stream: the fill and block counts of both inner streams. -/
def PrfPub {N : Usize} (a b : slhdsa.hash.PrfMsg N) : Prop :=
  a.inner256.fill = b.inner256.fill ∧ a.inner256.compressed = b.inner256.compressed ∧
    a.inner512.fill = b.inner512.fill ∧ a.inner512.compressed = b.inner512.compressed

theorem begin_loop0_body {N : Usize} (k k' : Array U8 N) (ip ip' op op' : Array U8 64#usize)
    (i : Usize) :
    Rel (hash.PrfMsg.begin_loop0.body k ip op i) (hash.PrfMsg.begin_loop0.body k' ip' op' i)
      (CFRel (fun p q => p.2.2 = q.2.2) (fun _ _ => True)) := by
  unfold hash.PrfMsg.begin_loop0.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem begin_loop0 {N : Usize} (k k' : Array U8 N) (ip ip' op op' : Array U8 64#usize)
    (i : Usize) :
    Rel (hash.PrfMsg.begin_loop0 k ip op i) (hash.PrfMsg.begin_loop0 k' ip' op' i)
      (fun _ _ => True) := by
  unfold hash.PrfMsg.begin_loop0
  refine Rel.loop (fun p q => p.2.2 = q.2.2) ?_ rfl
  rintro ⟨a, b, j⟩ ⟨a', b', j'⟩ (rfl : j = j')
  exact begin_loop0_body k k' a a' b b' j

theorem begin_loop1_body {N : Usize} (k k' : Array U8 N) (ip ip' op op' : Array U8 128#usize)
    (i : Usize) :
    Rel (hash.PrfMsg.begin_loop1.body k ip op i) (hash.PrfMsg.begin_loop1.body k' ip' op' i)
      (CFRel (fun p q => p.2.2 = q.2.2) (fun _ _ => True)) := by
  unfold hash.PrfMsg.begin_loop1.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem begin_loop1 {N : Usize} (k k' : Array U8 N) (ip ip' op op' : Array U8 128#usize)
    (i : Usize) :
    Rel (hash.PrfMsg.begin_loop1 k ip op i) (hash.PrfMsg.begin_loop1 k' ip' op' i)
      (fun _ _ => True) := by
  unfold hash.PrfMsg.begin_loop1
  refine Rel.loop (fun p q => p.2.2 = q.2.2) ?_ rfl
  rintro ⟨a, b, j⟩ ⟨a', b', j'⟩ (rfl : j = j')
  exact begin_loop1_body k k' a a' b b' j

theorem prf_begin {N : Usize} (k k' r r' : Array U8 N) :
    Rel (hash.PrfMsg.begin k r) (hash.PrfMsg.begin k' r') (fun a b => PrfPub a b) := by
  unfold hash.PrfMsg.begin
  ct_steps
  all_goals (ct_facts; simp_all [PrfPub, Ct.Sha256.StreamRel256, Ct.Sha512.StreamRel512])

theorem prf_absorb {N : Usize} (s s' : slhdsa.hash.PrfMsg N) (m m' : Slice U8)
    (hs : PrfPub s s') (hm : m.length = m'.length) :
    Rel (hash.PrfMsg.absorb s m) (hash.PrfMsg.absorb s' m') (fun a b => PrfPub a b) := by
  unfold hash.PrfMsg.absorb
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have r256 : Ct.Sha256.StreamRel256 s.inner256 s'.inner256 := ⟨h1, h2⟩
  have r512 : Ct.Sha512.StreamRel512 s.inner512 s'.inner512 := ⟨h3, h4⟩
  ct_steps
  all_goals (ct_facts; simp_all [PrfPub, Ct.Sha256.StreamRel256, Ct.Sha512.StreamRel512])

theorem prf_finish {N : Usize} (s s' : slhdsa.hash.PrfMsg N) (hs : PrfPub s s') :
    Rel (hash.PrfMsg.finish s) (hash.PrfMsg.finish s') (fun _ _ => True) := by
  unfold hash.PrfMsg.finish
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have r256 : Ct.Sha256.StreamRel256 s.inner256 s'.inner256 := ⟨h1, h2⟩
  have r512 : Ct.Sha512.StreamRel512 s.inner512 s'.inner512 := ⟨h3, h4⟩
  ct_steps
  all_goals (ct_facts; simp_all [PrfPub, Ct.Sha256.StreamRel256, Ct.Sha512.StreamRel512])

end Temp

/-- One layer of `ht_sign`: the message signed (`root`) is public. -/
theorem ht_sign_loop_body {N : Usize} (p : slhdsa.params.Params) (sk sk' : Array U8 N)
    (seed seed' : slhdsa.hash.Seed N) (sig sig' : alloc.vec.Vec U8) (root : Array U8 N)
    (tree : U64) (leaf j : U32) (h : sig.length = sig'.length) :
    Rel (ht.ht_sign_loop.body p sk seed sig root tree leaf j)
      (ht.ht_sign_loop.body p sk' seed' sig' root tree leaf j)
      (CFRel (fun p q => p.1.length = q.1.length ∧ p.2.2 = q.2.2) (fun p q => p.length = q.length)) := by
  unfold ht.ht_sign_loop.body ht.next_message
  ct_steps
  all_goals (ct_facts; simp_all)

/-! ## Verification: everything is public -/

@[ct_rel] theorem ht_verify {N : Usize} (p : slhdsa.params.Params) (m : Array U8 N) (sig : Slice U8)
    (seed : slhdsa.hash.Seed N) (t : U64) (l : U32) (r : Array U8 N) :
    Rel (ht.ht_verify p m sig seed t l r) (ht.ht_verify p m sig seed t l r)
      (fun a b => a = b) := (Rel.refl _).mono fun _ _ h => h.1

@[ct_rel] theorem slh_verify_internal (N : Usize) (p : slhdsa.params.Params) (m sig pk : Slice U8) :
    Rel (slh.slh_verify_internal N p m sig pk) (slh.slh_verify_internal N p m sig pk)
      (fun a b => a = b) := (Rel.refl _).mono fun _ _ h => h.1

@[ct_rel] theorem slh_verify_digest (N : Usize) (p : slhdsa.params.Params) (sig pk d : Slice U8) :
    Rel (slh.slh_verify_digest N p sig pk d) (slh.slh_verify_digest N p sig pk d)
      (fun a b => a = b) := (Rel.refl _).mono fun _ _ h => h.1

@[ct_rel] theorem verify_message (N : Usize) (p : slhdsa.params.Params) (m sig ctx pk : Slice U8) :
    Rel (slh.verify_message N p m sig ctx pk) (slh.verify_message N p m sig ctx pk)
      (fun a b => a = b) := (Rel.refl _).mono fun _ _ h => h.1

@[ct_rel] theorem slh_verify (N : Usize) (p : slhdsa.params.Params) (m sig ctx pk : Slice U8) :
    Rel (slh.slh_verify N p m sig ctx pk) (slh.slh_verify N p m sig ctx pk)
      (fun a b => a = b) := (Rel.refl _).mono fun _ _ h => h.1

@[ct_rel] theorem verify (N : Usize) (p : slhdsa.params.Params) (m sig ctx pk : Slice U8) :
    Rel (api.verify N p m sig ctx pk) (api.verify N p m sig ctx pk) (fun a b => a = b) :=
  (Rel.refl _).mono fun _ _ h => h.1

end Ct.Slh
