import Ct.Funs
import Ct.Tactic
import Ct.Util
import Ct.Facts
import Ct.Erase

/-!
# Constant time: the SHA-256 layer, portable compression

The part of `sha256.rs` and `sha256/lanes.rs` that does not depend on the build: the message schedule and the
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

@[ct_rel] theorem round_values (v v' : Array U32 8#usize) (k k' word word' : U32) :
    Rel (sha256.round_values v k word) (sha256.round_values v' k' word') (fun _ _ => True) := by
  unfold sha256.round_values
  ct_steps

@[ct_rel] theorem schedule_word (x x' y y' first first' middle middle' : U32) :
    Rel (sha256.schedule_word x y first middle) (sha256.schedule_word x' y' first' middle')
      (fun _ _ => True) := by
  unfold sha256.schedule_word
  ct_steps

/-! All the lane helpers are parametric in the number of blocks. The loop
positions are public; neither the schedule nor any working word is public. -/

variable {L : Usize}

private abbrev Work (l : Usize) := Array (Array U32 l) 8#usize
private abbrev Words (l : Usize) := Array (Array U32 l) 64#usize
private abbrev Blocks (l : Usize) := Array (Array U8 64#usize) l

@[ct_rel] theorem lanes_read (v v' : Work L) (lane : Usize) :
    Rel (sha256.lanes.read v lane)
      (sha256.lanes.read v' lane) (fun _ _ => True) := by
  unfold sha256.lanes.read sha256.lanes.read_loop
  refine Rel.loop (fun p q => p.2 = q.2) ?_ rfl
  rintro ⟨out1, i1⟩ ⟨out2, i2⟩ (rfl : i1 = i2)
  unfold sha256.lanes.read_loop.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem lanes_step_loop (v v' : Work L) (lane : Usize) (next next' : Array U32 8#usize)
    (i : Usize) :
    Rel (sha256.lanes.step_loop v lane next i)
      (sha256.lanes.step_loop v' lane next' i) (fun _ _ => True) := by
  unfold sha256.lanes.step_loop
  refine Rel.loop (fun p q => p.2 = q.2) ?_ rfl
  rintro ⟨b1, i1⟩ ⟨b2, i2⟩ (rfl : i1 = i2)
  unfold sha256.lanes.step_loop.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem lanes_step (v v' : Work L) (lane : Usize) (k k' : U32) (word word' : U32) :
    Rel (sha256.lanes.step v lane k word)
      (sha256.lanes.step v' lane k' word') (fun _ _ => True) := by
  unfold sha256.lanes.step
  ct_steps

@[ct_rel] theorem lanes_input_round_loop (v v' : Work L) (w w' : Words L)
    (blocks blocks' : Blocks L) (i : Usize) (k k' : U32) (lane : Usize) :
    Rel (sha256.lanes.input_round_loop v w blocks i k lane)
      (sha256.lanes.input_round_loop v' w' blocks' i k' lane) (fun _ _ => True) := by
  unfold sha256.lanes.input_round_loop
  refine Rel.loop (fun p q => p.2.2 = q.2.2) ?_ rfl
  rintro ⟨a1, b1, i1⟩ ⟨a2, b2, i2⟩ (rfl : i1 = i2)
  unfold sha256.lanes.input_round_loop.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem lanes_input_round (v v' : Work L) (w w' : Words L) (blocks blocks' : Blocks L)
    (i : Usize) :
    Rel (sha256.lanes.input_round v w blocks i)
      (sha256.lanes.input_round v' w' blocks' i) (fun _ _ => True) := by
  unfold sha256.lanes.input_round
  ct_steps

@[ct_rel] theorem lanes_schedule_round_loop (v v' : Work L) (w w' : Words L) (i : Usize)
    (k k' : U32) (x x' : Array U32 L) (y y' : Array U32 L) (first first' : Array U32 L)
    (middle middle' : Array U32 L) (lane : Usize) :
    Rel (sha256.lanes.schedule_round_loop v w i k x y first middle lane)
      (sha256.lanes.schedule_round_loop v' w' i k' x' y' first' middle' lane)
    (fun _ _ => True) := by
  unfold sha256.lanes.schedule_round_loop
  refine Rel.loop (fun p q => p.2.2 = q.2.2) ?_ rfl
  rintro ⟨a1, b1, i1⟩ ⟨a2, b2, i2⟩ (rfl : i1 = i2)
  unfold sha256.lanes.schedule_round_loop.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem lanes_schedule_round (v v' : Work L) (w w' : Words L) (i : Usize) :
    Rel (sha256.lanes.schedule_round v w i)
      (sha256.lanes.schedule_round v' w' i) (fun _ _ => True) := by
  unfold sha256.lanes.schedule_round
  ct_steps

@[ct_rel] theorem lanes_compress_loop0 (blocks blocks' : Blocks L) (w w' : Words L)
    (v v' : Work L) (i : Usize) :
    Rel (sha256.lanes.compress_loop0 blocks w v i)
      (sha256.lanes.compress_loop0 blocks' w' v' i) (fun p q => p.2.2 = q.2.2) := by
  unfold sha256.lanes.compress_loop0
  refine Rel.loop (fun p q => p.2.2 = q.2.2) ?_ rfl
  rintro ⟨a1, b1, i1⟩ ⟨a2, b2, i2⟩ (rfl : i1 = i2)
  unfold sha256.lanes.compress_loop0.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem lanes_compress_loop1 (w w' : Words L) (v v' : Work L) (i : Usize) :
    Rel (sha256.lanes.compress_loop1 w v i)
      (sha256.lanes.compress_loop1 w' v' i) (fun _ _ => True) := by
  unfold sha256.lanes.compress_loop1
  refine Rel.loop (fun p q => p.2.2 = q.2.2) ?_ rfl
  rintro ⟨a1, b1, i1⟩ ⟨a2, b2, i2⟩ (rfl : i1 = i2)
  unfold sha256.lanes.compress_loop1.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem lanes_compress_loop2 (state state' : Array U32 8#usize) (v v' : Work L)
    (out out' : Array (Array U32 8#usize) L) (lane : Usize) :
    Rel (sha256.lanes.compress_loop2 state v out lane)
      (sha256.lanes.compress_loop2 state' v' out' lane) (fun _ _ => True) := by
  unfold sha256.lanes.compress_loop2
  refine Rel.loop (fun p q => p.2 = q.2) ?_ rfl
  rintro ⟨b1, i1⟩ ⟨b2, i2⟩ (rfl : i1 = i2)
  unfold sha256.lanes.compress_loop2.body
  ct_steps
  all_goals simp_all

@[ct_rel] theorem lanes_compress (state state' : Array U32 8#usize) (blocks blocks' : Blocks L) :
    Rel (sha256.lanes.compress state blocks)
      (sha256.lanes.compress state' blocks') (fun _ _ => True) := by
  unfold sha256.lanes.compress
  ct_steps

@[ct_rel] theorem compress_portable (state state' : Array U32 8#usize) (data data' : Slice U8)
    (off : Usize) (h : data.length = data'.length) :
    Rel (sha256.compress_portable state data off) (sha256.compress_portable state' data' off)
      (fun _ _ => True) := by
  unfold sha256.compress_portable
  ct_steps

end Ct.Sha256
