# Aeneas patches

`scripts/extract.sh`, `scripts/extract-hw.sh` and the Lean proofs need an Aeneas
with these additions. The base is upstream Aeneas
`2e3d4488280bb8a95411db81019a7854a784861f`; the same changes are on the branch
`rust-pq-fixes` of <https://github.com/0xalpharush/aeneas>.

`rust-pq-fixes.patch` adds:

- A Lean model of `saturating_mul` for every integer type
  (`Std/Scalar/SaturatingOps.lean`), registered as a builtin in
  `src/extract/ExtractBuiltin.ml`, with value lemmas for unsigned
  `saturating_add` / `saturating_sub` / `saturating_mul`.
- `TryFrom` models for every unsigned narrowing pair
  (`Std/Scalar/CoreConvertNum.lean`; upstream has only `u32::try_from(usize)`),
  each with an `@[step]` spec derived from one generic
  `core.num.tryFromUScalar.step_spec`.
- `Debug for TryFromIntError` (`Std/Scalar/Fmt.lean`), a simplistic model like
  upstream's `Debug` for integers, so that `u32::try_from(x).expect(..)` extracts
  without an axiom (`Result::expect` takes the error type's `Debug` instance).
- Lean-only renaming of a local variable whose name equals the leading namespace
  of an extracted type (`src/extract/ExtractBase.ml`). A Rust parameter
  `family: HashFamily` in the `family` module otherwise shadows that namespace,
  and `family.HashFamily.Sha2` stops elaborating; the local becomes `family1`.

## Applying

`scripts/setup-aeneas.sh` clones Aeneas at that commit into `.tools/aeneas`,
applies the patch and builds Aeneas and Charon (CI runs the same script).

The patch also contains `src/extract/ExtractBuiltinLean.ml`, which is
generated from the patched Lean library, so building Aeneas needs no Lean.
After changing the Lean library, regenerate it and refresh the patch:

```bash
cd .tools/aeneas
(cd backends/lean && lake build && lake exe extract)
git diff > ../../aeneas-patches/rust-pq-fixes.patch
```
