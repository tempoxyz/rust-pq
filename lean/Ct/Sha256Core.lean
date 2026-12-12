import Ct.Funs
import Ct.Tactic
import Ct.Util
import Ct.Facts
import Ct.Erase

/-!
# Constant time: the SHA-256 layer, portable compression

The part of `sha256.rs` that does not depend on the build: the message schedule and the
portable compression function. `sha256::compress` itself is in `Ct/CompressTop.lean` (one per
build), the rest of the module in `Ct/Sha256.lean`.

For every function of `rust/src/sha256.rs` (as translated), two runs on data of the same
lengths, with the same offsets and other public arguments, have the same trace; their results
are again of equal length (arrays: by their type; vectors: stated). Secret buffers enter only
through their lengths: a caller needs nothing but length equality for them.
-/

open Aeneas Aeneas.Std Ct

namespace Ct.Sha256

open slhdsa_leak

@[ct_rel] theorem load_be32 (data data' : Slice U8) (off : Usize)
    (h : data.length = data'.length) :
    Rel (sha256.load_be32 data off) (sha256.load_be32 data' off) (fun _ _ => True) := by
  unfold sha256.load_be32
  ct_steps

@[ct_rel] theorem round (v v' : Array U32 8#usize) (w w' : Array U32 64#usize)
    (i : Usize) (word word' : U32) :
    Rel (sha256.round v w i word) (sha256.round v' w' i word') (fun _ _ => True) := by
  unfold sha256.round
  ct_steps

@[ct_rel] theorem schedule_round (v v' : Array U32 8#usize)
    (w w' : Array U32 64#usize) (i : Usize) :
    Rel (sha256.schedule_round v w i) (sha256.schedule_round v' w' i) (fun _ _ => True) := by
  unfold sha256.schedule_round
  ct_steps

/-- The block length and round index are public. Neither the words produced
so far nor the eight working variables need to agree across runs. -/
@[ct_rel] theorem compress_portable_loop0 (block block' : Slice U8)
    (w w' : Array U32 64#usize) (v v' : Array U32 8#usize) (i : Usize)
    (h : block.length = block'.length) :
    Rel (sha256.compress_portable_loop0 block w v i) (sha256.compress_portable_loop0 block' w' v' i)
      (fun p q => p.2.2 = q.2.2) := by
  unfold sha256.compress_portable_loop0
  refine Rel.loop (fun p q => p.2.2 = q.2.2) ?_ rfl
  rintro ⟨w1, v1, i1⟩ ⟨w2, v2, i2⟩ (rfl : i1 = i2)
  unfold sha256.compress_portable_loop0.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem compress_portable_loop1 (w w' : Array U32 64#usize)
    (v v' : Array U32 8#usize) (i : Usize) :
    Rel (sha256.compress_portable_loop1 w v i) (sha256.compress_portable_loop1 w' v' i)
      (fun _ _ => True) := by
  unfold sha256.compress_portable_loop1
  refine Rel.loop (fun p q => p.2.2 = q.2.2) ?_ rfl
  rintro ⟨w1, v1, i1⟩ ⟨w2, v2, i2⟩ (rfl : i1 = i2)
  unfold sha256.compress_portable_loop1.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem compress_portable (state state' : Array U32 8#usize) (data data' : Slice U8)
    (off : Usize) (h : data.length = data'.length) :
    Rel (sha256.compress_portable state data off) (sha256.compress_portable state' data' off)
      (fun _ _ => True) := by
  unfold sha256.compress_portable
  ct_steps

end Ct.Sha256
