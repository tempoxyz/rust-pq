# Aeneas patches

`scripts/extract.sh`, `scripts/extract-hw.sh`, and the Lean proofs apply
`rust-pq-fixes.patch` on top of upstream Aeneas
`2e3d4488280bb8a95411db81019a7854a784861f`.

`rust-pq-fixes.patch` adds:

- A Lean model of `saturating_mul` for every integer type
  (`Std/Scalar/SaturatingOps.lean`), registered as a builtin in
  `src/extract/ExtractBuiltin.ml`, with value lemmas for unsigned
  `saturating_add` / `saturating_sub` / `saturating_mul`.
- `TryFrom` models for every unsigned narrowing pair
  (`Std/Scalar/CoreConvertNum.lean`; upstream has only `u32::try_from(usize)`),
  each with an `@[step]` spec derived from `core.num.tryFromUScalar.step_spec`.
- `Debug for TryFromIntError` (`Std/Scalar/Fmt.lean`), so that
  `u32::try_from(x).expect(..)` extracts without an axiom.

## Applying

`scripts/setup-aeneas.sh` (full OCaml + Charon build) and
`scripts/setup-aeneas-lean.sh` (Lean library only) clone Aeneas at that commit
into `.tools/aeneas` and apply `aeneas-patches/rust-pq-fixes.patch`.

The patch includes regenerated `src/extract/ExtractBuiltinLean.ml`, so building
Aeneas does not require Lean. After changing the Aeneas Lean library, regenerate
it and refresh the patch:

```bash
cd .tools/aeneas
(cd backends/lean && lake build && lake exe extract)
git diff > ../../aeneas-patches/rust-pq-fixes.patch
```
