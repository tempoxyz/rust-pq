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

theorem load_block_loop_body (block block' : Slice U8) (w w' : Array U32 64#usize)
    (i : Usize) (h : block.length = block'.length) :
    Rel (sha256.load_block_loop.body block w i) (sha256.load_block_loop.body block' w' i)
      (CFRel (fun p q => p.2 = q.2) (fun _ _ => True)) := by
  unfold sha256.load_block_loop.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem load_block_loop (block block' : Slice U8)
    (w w' : Array U32 64#usize) (i : Usize) (h : block.length = block'.length) :
    Rel (sha256.load_block_loop block w i) (sha256.load_block_loop block' w' i)
      (fun _ _ => True) := by
  unfold sha256.load_block_loop
  refine Rel.loop (fun p q => p.2 = q.2) ?_ rfl
  rintro ⟨w1, i1⟩ ⟨w1', i1'⟩ (rfl : i1 = i1')
  exact load_block_loop_body block block' w1 w1' i1 h

@[ct_rel] theorem load_block (data data' : Slice U8) (off : Usize)
    (h : data.length = data'.length) :
    Rel (sha256.load_block data off) (sha256.load_block data' off) (fun _ _ => True) := by
  unfold sha256.load_block
  ct_steps

theorem expand_loop_body (t : Usize) (w w' : Array U32 64#usize) (i : Usize) :
    Rel (sha256.expand_loop.body t w i) (sha256.expand_loop.body t w' i)
      (CFRel (fun p q => p.2 = q.2) (fun _ _ => True)) := by
  unfold sha256.expand_loop.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem expand_loop (w w' : Array U32 64#usize) (t i : Usize) :
    Rel (sha256.expand_loop w t i) (sha256.expand_loop w' t i) (fun _ _ => True) := by
  unfold sha256.expand_loop
  refine Rel.loop (fun p q => p.2 = q.2) ?_ rfl
  rintro ⟨w1, i1⟩ ⟨w1', i1'⟩ (rfl : i1 = i1')
  exact expand_loop_body t w1 w1' i1

@[ct_rel] theorem expand (w w' : Array U32 64#usize) (fr t : Usize) :
    Rel (sha256.expand w fr t) (sha256.expand w' fr t) (fun _ _ => True) := by
  unfold sha256.expand
  ct_steps

@[ct_rel] theorem round (a b c d e f g h k w a' b' c' d' e' f' g' h' k' w' : U32) :
    Rel (sha256.round a b c d e f g h k w) (sha256.round a' b' c' d' e' f' g' h' k' w')
      (fun _ _ => True) := by
  unfold sha256.round
  ct_steps

set_option maxHeartbeats 1600000 in
@[ct_rel] theorem rounds8 (s s' : Array U32 8#usize) (w w' : Array U32 64#usize) (i : Usize) :
    Rel (sha256.rounds8 s w i) (sha256.rounds8 s' w' i) (fun _ _ => True) := by
  unfold sha256.rounds8
  ct_steps

theorem compress_portable_loop_body (w w' : Array U32 64#usize) (s s' : Array U32 8#usize)
    (i : Usize) :
    Rel (sha256.compress_portable_loop.body w s i) (sha256.compress_portable_loop.body w' s' i)
      (CFRel (fun p q => p.2.2 = q.2.2) (fun _ _ => True)) := by
  unfold sha256.compress_portable_loop.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem compress_portable_loop (w w' : Array U32 64#usize) (s s' : Array U32 8#usize)
    (i : Usize) :
    Rel (sha256.compress_portable_loop w s i) (sha256.compress_portable_loop w' s' i)
      (fun _ _ => True) := by
  unfold sha256.compress_portable_loop
  refine Rel.loop (fun p q => p.2.2 = q.2.2) ?_ rfl
  rintro ⟨w, s, i⟩ ⟨w', s', i'⟩ (rfl : i = i')
  exact compress_portable_loop_body w w' s s' i

@[ct_rel] theorem compress_portable (state state' : Array U32 8#usize) (data data' : Slice U8)
    (off : Usize) (h : data.length = data'.length) :
    Rel (sha256.compress_portable state data off) (sha256.compress_portable state' data' off)
      (fun _ _ => True) := by
  unfold sha256.compress_portable
  ct_steps


end Ct.Sha256
