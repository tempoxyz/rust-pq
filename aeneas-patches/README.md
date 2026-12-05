# Aeneas patches

`scripts/extract.sh`, `scripts/extract-hw.sh`, and the Lean proofs apply
`rust-pq-fixes.patch` on top of upstream Aeneas
`2e3d4488280bb8a95411db81019a7854a784861f`.

`rust-pq-fixes.patch` adds Lean stdlib models, `@[step]`/`@[simp]` specs, and
regenerated `src/extract/ExtractBuiltinLean.ml` entries for:

- **Scalar arithmetic & conversions:**
  - `saturating_mul` for every integer type (`Std/Scalar/SaturatingOps.lean`,
    registered in `src/extract/ExtractBuiltin.ml`) with value lemmas for
    unsigned `saturating_add` / `saturating_sub` / `saturating_mul`.
  - `checked_shl` and `checked_shr` for all 12 integer types
    (`Std/Scalar/CheckedOps/{Shl,Shr}.lean`).
  - `next_multiple_of` for all 6 unsigned integer types
    (`Std/Scalar/DivCeil.lean`).
  - `TryFrom` for every unsigned narrowing pair (`Std/Scalar/CoreConvertNum.lean`)
    and `Debug for TryFromIntError` (`Std/Scalar/Fmt.lean`).
- **Slices, fixed-size chunks, and arrays:**
  - `first`, `first_mut`, `last`, `last_mut`, `split_first`, `split_first_mut`,
    `split_last`, `split_last_mut`, `split_at_checked`, and
    `split_at_mut_checked` (`Std/Slice.lean`).
  - `first_chunk`, `first_chunk_mut`, `last_chunk`, `last_chunk_mut`,
    `split_first_chunk`, `split_first_chunk_mut`, `split_last_chunk`,
    `split_last_chunk_mut`, `as_chunks`, and `as_chunks_mut`
    (`Std/Array/ArraySlice.lean`).
  - `Array::map`, `each_ref`, and `each_mut` (`Std/Array/FromFn.lean`).
- **Iterators & adapters:**
  - `Iterator` instances for `Zip`, `Rev`, `TakeWhile`, `Map`, `Chain`, `Skip`,
    `Copied`, and `Cloned`, plus `Iterator::{map, chain, skip, copied, cloned,
    fold, for_each, sum}` (`Std/Core/Iter.lean`).
  - `DoubleEndedIterator` for `RangeInclusive`, `slice::Iter`, `Chunks`, and
    `ChunksExact` (`Std/RangeIter.lean`, `Std/SliceIter.lean`).
  - `chunks`, `chunks_mut`, and `chunks_exact_mut` (including
    `ChunksExactMut::into_remainder`) (`Std/SliceIter.lean`).
  - `IntoIterator` for `&Vec<T>` and `&mut Vec<T>` (`Std/Alloc/Vec/IntoIter.lean`).
- **`Option`, `Result`, `Vec`, and `core::mem`:**
  - `Option::{copied, cloned, as_ref, as_mut, and_then, map_or, map_or_else,
    ok_or_else, unwrap_or_else, unwrap_or_default}` and `bool::then_some`
    (`Std/Core/CoreOption.lean`).
  - `Result::{is_err, ok, err, as_ref, as_mut, and_then, unwrap_or_else,
    unwrap_or_default}` (`Std/Core/CoreResult.lean`).
  - `Vec::{as_slice, as_mut_slice, clear, truncate, pop}` (`Std/Alloc/Vec.lean`).
  - `core::mem::drop` (`Std/Core/Core.lean`).

### Remaining Aeneas trait-level boundary

Mutable-region iterators (`IterMut`, `ChunksMut`, `ChunksExactMut`) carry an
extra backward function on `next` and extract cleanly in direct `for` loops,
while chaining them through generic shared-only `Iterator` adapters (such as
`slice.iter_mut().enumerate()` or `a.iter_mut().zip(b.iter())`) remains a
trait-level Aeneas limitation because `Iterator::next` has a single signature.

## Applying

`scripts/setup-aeneas.sh` (full OCaml + Charon build) and
`scripts/setup-aeneas-lean.sh` (Lean library only) clone Aeneas at that commit
into `.tools/aeneas` and apply `aeneas-patches/rust-pq-fixes.patch`. If
`.tools/aeneas` has unexported local edits, both scripts abort unless `CI` is
set or `FORCE_RESET=1` is passed.

The patch includes regenerated `src/extract/ExtractBuiltinLean.ml`, so building
Aeneas does not require Lean. After changing the Aeneas Lean library, regenerate
it and refresh the patch:

```bash
cd .tools/aeneas
(cd backends/lean && lake build && lake exe extract)
git add -N backends/lean/Aeneas/Std/... # if new files were added
git diff > ../../aeneas-patches/rust-pq-fixes.patch
```
