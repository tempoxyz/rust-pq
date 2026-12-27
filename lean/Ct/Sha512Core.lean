import Ct.Sha256

/-!
# Constant time: the SHA-512 layer, up to the portable compression function

`sha512.rs` is SHA-256's code on 64-bit words, 80 rounds, 128-byte blocks and a 128-bit length
field; the lemmas are those of `Ct/Sha256Core.lean` and `Ct/Sha256.lean`. For every function, two
runs on data of the same lengths, with the same offsets and other public arguments, have the
same trace; vectors keep equal lengths. Secret buffers enter only through their lengths.
-/

open Aeneas Aeneas.Std Ct

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Ct.Sha512

open slhdsa_leak

@[ct_rel] theorem load_be64 (data data' : Slice U8) (off : Usize)
    (h : data.length = data'.length) :
    Rel (sha512.load_be64 data off) (sha512.load_be64 data' off) (fun _ _ => True) := by
  unfold sha512.load_be64
  ct_steps

@[ct_rel] theorem round (v v' : Array U64 8#usize) (w w' : Array U64 80#usize)
    (i : Usize) (word word' : U64) :
    Rel (sha512.round v w i word) (sha512.round v' w' i word') (fun _ _ => True) := by
  unfold sha512.round
  ct_steps

@[ct_rel] theorem schedule_round (v v' : Array U64 8#usize)
    (w w' : Array U64 80#usize) (i : Usize) :
    Rel (sha512.schedule_round v w i) (sha512.schedule_round v' w' i) (fun _ _ => True) := by
  unfold sha512.schedule_round
  ct_steps

/-- The block length and round index are public. Neither the words produced
so far nor the eight working variables need to agree across runs. -/
@[ct_rel] theorem compress_portable_loop0 (block block' : Slice U8)
    (w w' : Array U64 80#usize) (v v' : Array U64 8#usize) (i : Usize)
    (h : block.length = block'.length) :
    Rel (sha512.compress_portable_loop0 block w v i) (sha512.compress_portable_loop0 block' w' v' i)
      (fun p q => p.2.2 = q.2.2) := by
  unfold sha512.compress_portable_loop0
  refine Rel.loop (fun p q => p.2.2 = q.2.2) ?_ rfl
  rintro ⟨w1, v1, i1⟩ ⟨w2, v2, i2⟩ (rfl : i1 = i2)
  unfold sha512.compress_portable_loop0.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem compress_portable_loop1 (w w' : Array U64 80#usize)
    (v v' : Array U64 8#usize) (i : Usize) :
    Rel (sha512.compress_portable_loop1 w v i) (sha512.compress_portable_loop1 w' v' i)
      (fun _ _ => True) := by
  unfold sha512.compress_portable_loop1
  refine Rel.loop (fun p q => p.2.2 = q.2.2) ?_ rfl
  rintro ⟨w1, v1, i1⟩ ⟨w2, v2, i2⟩ (rfl : i1 = i2)
  unfold sha512.compress_portable_loop1.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem compress_portable (state state' : Array U64 8#usize) (data data' : Slice U8)
    (off : Usize) (h : data.length = data'.length) :
    Rel (sha512.compress_portable state data off) (sha512.compress_portable state' data' off)
      (fun _ _ => True) := by
  unfold sha512.compress_portable
  ct_steps

end Ct.Sha512
