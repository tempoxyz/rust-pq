import Ct.Compress512Top

/-!
# Constant time: the SHA-512 layer (continuing `Ct/Sha512Core.lean`)
-/

open Aeneas Aeneas.Std Ct

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Ct.Sha512

open slhdsa_leak

theorem digest_loop_body (state state' : Array U64 8#usize) (out out' : Array U8 64#usize)
    (i : Usize) :
    Rel (sha512.digest_loop.body state out i) (sha512.digest_loop.body state' out' i)
      (CFRel (fun p q => p.2 = q.2) (fun _ _ => True)) := by
  unfold sha512.digest_loop.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem digest_loop (state state' : Array U64 8#usize) (out out' : Array U8 64#usize)
    (i : Usize) :
    Rel (sha512.digest_loop state out i) (sha512.digest_loop state' out' i) (fun _ _ => True) := by
  unfold sha512.digest_loop
  refine Rel.loop (fun p q => p.2 = q.2) ?_ rfl
  rintro ⟨o, i⟩ ⟨o', i'⟩ (rfl : i = i')
  exact digest_loop_body state state' o o' i

@[ct_rel] theorem digest (state state' : Array U64 8#usize) :
    Rel (sha512.digest state) (sha512.digest state') (fun _ _ => True) := by
  unfold sha512.digest
  ct_steps

theorem pad_loop_body (len : Usize) (bitlen : U128) (p p' : Array U8 256#usize) (i : Usize) :
    Rel (sha512.pad_loop.body len bitlen p i) (sha512.pad_loop.body len bitlen p' i)
      (CFRel (fun q q' => q.2 = q'.2) (fun _ _ => True)) := by
  unfold sha512.pad_loop.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem pad_loop (p p' : Array U8 256#usize) (len : Usize) (bitlen : U128) (i : Usize) :
    Rel (sha512.pad_loop p len bitlen i) (sha512.pad_loop p' len bitlen i) (fun _ _ => True) := by
  unfold sha512.pad_loop
  refine Rel.loop (fun q q' => q.2 = q'.2) ?_ rfl
  rintro ⟨a, j⟩ ⟨a', j'⟩ (rfl : j = j')
  exact pad_loop_body len bitlen a a' j

@[ct_rel] theorem pad (msg msg' : Slice U8) (pre : Usize) (h : msg.length = msg'.length) :
    Rel (sha512.pad msg pre) (sha512.pad msg' pre) (fun q q' => q.2 = q'.2) := by
  unfold sha512.pad
  simp only [(Facts.slice_len_congr h).symm]
  ct_steps

theorem sha512_from_loop0_body (msg msg' : Slice U8) (st st' : Array U64 8#usize) (off : Usize)
    (h : msg.length = msg'.length) :
    Rel (sha512.sha512_from_loop0.body msg st off) (sha512.sha512_from_loop0.body msg' st' off)
      (CFRel (fun p q => p.2 = q.2) (fun p q => p.2 = q.2)) := by
  unfold sha512.sha512_from_loop0.body
  simp only [(Facts.slice_len_congr h).symm]
  ct_steps
  all_goals simp_all

@[ct_rel] theorem sha512_from_loop0 (msg msg' : Slice U8) (st st' : Array U64 8#usize)
    (off : Usize) (h : msg.length = msg'.length) :
    Rel (sha512.sha512_from_loop0 msg st off) (sha512.sha512_from_loop0 msg' st' off)
      (fun p q => p.2 = q.2) := by
  unfold sha512.sha512_from_loop0
  refine Rel.loop (fun p q => p.2 = q.2) ?_ rfl
  rintro ⟨s, o⟩ ⟨s', o'⟩ (rfl : o = o')
  exact sha512_from_loop0_body msg msg' s s' o h

theorem sha512_from_loop1_body (p p' : Array U8 256#usize) (len : Usize)
    (st st' : Array U64 8#usize) (o : Usize) :
    Rel (sha512.sha512_from_loop1.body p len st o) (sha512.sha512_from_loop1.body p' len st' o)
      (CFRel (fun a b => a.2 = b.2) (fun _ _ => True)) := by
  unfold sha512.sha512_from_loop1.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem sha512_from_loop1 (st st' : Array U64 8#usize) (p p' : Array U8 256#usize)
    (len : Usize) (o : Usize) :
    Rel (sha512.sha512_from_loop1 st p len o) (sha512.sha512_from_loop1 st' p' len o)
      (fun _ _ => True) := by
  unfold sha512.sha512_from_loop1
  refine Rel.loop (fun a b => a.2 = b.2) ?_ rfl
  rintro ⟨s, o⟩ ⟨s', o'⟩ (rfl : o = o')
  exact sha512_from_loop1_body p p' len s s' o

@[ct_rel] theorem sha512_from (state state' : Array U64 8#usize) (pre : Usize)
    (msg msg' : Slice U8) (h : msg.length = msg'.length) :
    Rel (sha512.sha512_from state pre msg) (sha512.sha512_from state' pre msg')
      (fun _ _ => True) := by
  unfold sha512.sha512_from
  simp only [(Facts.slice_len_congr h).symm]
  ct_steps

@[ct_rel] theorem sha512 (msg msg' : Slice U8) (h : msg.length = msg'.length) :
    Rel (sha512.sha512 msg) (sha512.sha512 msg') (fun _ _ => True) := by
  unfold sha512.sha512
  ct_steps

theorem hmac_sha512_loop_body (key key' : Slice U8) (inner inner' outer outer' : alloc.vec.Vec U8)
    (i : Usize) (hk : key.length = key'.length) (hi : inner.length = inner'.length)
    (ho : outer.length = outer'.length) :
    Rel (sha512.hmac_sha512_loop.body key inner outer i)
      (sha512.hmac_sha512_loop.body key' inner' outer' i)
      (CFRel (fun p q => p.1.length = q.1.length ∧ p.2.1.length = q.2.1.length ∧ p.2.2 = q.2.2)
        (fun p q => p.1.length = q.1.length ∧ p.2.length = q.2.length)) := by
  unfold sha512.hmac_sha512_loop.body
  simp only [(Facts.slice_len_congr hk).symm]
  ct_steps
  all_goals (ct_facts; simp_all)

@[ct_rel] theorem hmac_sha512_loop (key key' : Slice U8) (inner inner' outer outer' : alloc.vec.Vec U8)
    (i : Usize) (hk : key.length = key'.length) (hi : inner.length = inner'.length)
    (ho : outer.length = outer'.length) :
    Rel (sha512.hmac_sha512_loop key inner outer i) (sha512.hmac_sha512_loop key' inner' outer' i)
      (fun p q => p.1.length = q.1.length ∧ p.2.length = q.2.length) := by
  unfold sha512.hmac_sha512_loop
  refine Rel.loop
    (fun p q => p.1.length = q.1.length ∧ p.2.1.length = q.2.1.length ∧ p.2.2 = q.2.2)
    ?_ ⟨hi, ho, rfl⟩
  rintro ⟨a, b, j⟩ ⟨a', b', j'⟩ ⟨ha, hb, (rfl : j = j')⟩
  exact hmac_sha512_loop_body key key' a a' b b' j hk ha hb

@[ct_rel] theorem hmac_sha512 (key key' msg msg' : Slice U8) (hk : key.length = key'.length)
    (hm : msg.length = msg'.length) :
    Rel (sha512.hmac_sha512 key msg) (sha512.hmac_sha512 key' msg') (fun _ _ => True) := by
  unfold sha512.hmac_sha512
  ct_steps


/-! ## The streaming state `hash::Sha512Stream`

The state and the buffer are secret; the number of buffered bytes `fill` and the number of
bytes already compressed `compressed` are public (they depend only on the lengths of what was
absorbed): two streams are related when these agree. -/

/-- Two streams with the same public counters. -/
def StreamRel512 (s s' : slhdsa.hash.Sha512Stream) : Prop :=
  s.fill = s'.fill ∧ s.compressed = s'.compressed

@[ct_rel] theorem stream_resume (state state' : Array U64 8#usize) (compressed : Usize) :
    Rel (hash.Sha512Stream.resume state compressed) (hash.Sha512Stream.resume state' compressed)
      StreamRel512 := by
  unfold hash.Sha512Stream.resume
  ct_steps
  simp [StreamRel512]

theorem stream_absorb_loop_body (m m' : Slice U8) (state state' : Array U64 8#usize)
    (compressed «at» : Usize) (h : m.length = m'.length) :
    Rel (hash.Sha512Stream.absorb_loop.body m state compressed «at»)
      (hash.Sha512Stream.absorb_loop.body m' state' compressed «at»)
      (CFRel (fun a b => a.2 = b.2) (fun a b => a.2 = b.2)) := by
  unfold hash.Sha512Stream.absorb_loop.body
  simp only [(Facts.slice_len_congr h).symm]
  ct_steps
  all_goals simp_all

@[ct_rel] theorem stream_absorb_loop (m m' : Slice U8) (state state' : Array U64 8#usize)
    (compressed «at» : Usize) (h : m.length = m'.length) :
    Rel (hash.Sha512Stream.absorb_loop m state compressed «at»)
      (hash.Sha512Stream.absorb_loop m' state' compressed «at») (fun a b => a.2 = b.2) := by
  unfold hash.Sha512Stream.absorb_loop
  refine Rel.loop (fun a b => a.2 = b.2) ?_ rfl
  rintro ⟨s, c, a⟩ ⟨s', c', a'⟩ hq
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  exact stream_absorb_loop_body m m' s s' c a h

@[ct_rel] theorem stream_absorb (self self' : slhdsa.hash.Sha512Stream) (m m' : Slice U8)
    (hs : StreamRel512 self self') (h : m.length = m'.length) :
    Rel (hash.Sha512Stream.absorb self m) (hash.Sha512Stream.absorb self' m') StreamRel512 := by
  obtain ⟨st, buf, fill, c⟩ := self
  obtain ⟨st', buf', fill', c'⟩ := self'
  obtain ⟨hf, hc⟩ := hs
  simp only at hf hc
  subst hf hc
  unfold hash.Sha512Stream.absorb
  simp only [(Facts.slice_len_congr h).symm]
  ct_steps
  all_goals (ct_facts; simp_all [StreamRel512])

@[ct_rel] theorem stream_finish (self self' : slhdsa.hash.Sha512Stream) (hs : StreamRel512 self self') :
    Rel (hash.Sha512Stream.finish self) (hash.Sha512Stream.finish self') (fun _ _ => True) := by
  obtain ⟨st, buf, fill, c⟩ := self
  obtain ⟨st', buf', fill', c'⟩ := self'
  obtain ⟨hf, hc⟩ := hs
  simp only at hf hc
  subst hf hc
  unfold hash.Sha512Stream.finish
  ct_steps

end Ct.Sha512
