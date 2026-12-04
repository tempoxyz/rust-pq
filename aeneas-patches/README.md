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

## Applying

```bash
git clone https://github.com/AeneasVerif/aeneas .tools/aeneas
cd .tools/aeneas
git checkout 2e3d4488280bb8a95411db81019a7854a784861f
git apply ../../aeneas-patches/rust-pq-fixes.patch
# Regenerate the builtin table from the patched Lean library
# (src/extract/ExtractBuiltinLean.ml is generated; do not edit it by hand).
(cd backends/lean && lake build && lake exe extract)
gmake  # GNU make (on macOS: brew install make), in the opam switch of the Aeneas README;
       # then build Charon as that README describes
```
