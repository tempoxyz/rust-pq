# AGENTS.md

Engineering, testing, and proof conventions for `rust-pq`, a Rust implementation of all twelve pure FIPS 205 (SLH-DSA) parameter sets (six SHA-2, six SHAKE) with Lean 4 functional, constant-time, and cryptographic security proofs.

## Verification model at a glance

- **Charon and Aeneas** extract Rust code into pure Lean 4 definitions (`Funs.lean` and `Types.lean`). Any Rust function left opaque during extraction requires a hand-written `External` Lean model (`TypesExternal.lean`, `FunsExternal.lean`) using pure Lean `def`s (never `axiom`s), which expands the trusted computing base.
- **Refinement proofs** prove that extracted Rust functions match the pure FIPS 205 specification in `lean/Spec/` (functional equivalence, termination, and absence of panics or overflows).
- **Constant-time (`Ct`) proofs** instrument the extracted Lean functions with a leakage model (`Ct/Model.lean` plus build-specific `Ct/ModelBuild.lean`) to prove that branches and memory accesses do not depend on secret data.
- **Security reductions** use **VCVio** (a Lean 4 probabilistic cryptographic proof library) in `security/` to prove classical-adversary unforgeability bounds (SUF/EUF-CMA) in the standard and ideal hash models for the verified Rust functions.
- **Headline theorems** in `lean/` (portable `default` build) and `lean-hw/` (`hw-sha2` Arm-intrinsic build) cover correctness, API, encoding, adapter, and constant-time guarantees. They are listed in `scripts/lean-headline-theorems.txt` and audited via `scripts/check-lean-axioms.sh <lean|lean-hw>`, which exports proof terms with `leanexport` and re-checks them across independent Lean kernels using `lake check --from-export --paranoid`. Security reduction headlines in `security/` (and its `hw-sha2` wrapper `security-hw/`) are audited via `#print axioms` in `security/scripts/check.sh` and `security-hw/scripts/check.sh`.
- **Shared Lean sources via Lake `srcDir`:** Lake allows one workspace to compile source libraries in place from a sibling directory without copying files. `lean-hw/` and `security/` compile `lean/Spec/` in place, and `security-hw/` compiles `security/` in place over `lean-hw/`.

## Repository layout

| Path | Role |
| --- | --- |
| `rust/` | Core `slhdsa` crate written in the Aeneas-translatable subset of Rust. Nested feature tiers: `default` (portable safe Rust) < `hw-sha2` (AArch64 SHA-256/SHA-512 intrinsics) < `platform-sha2` (runtime-dispatched SHA-2/SHAKE kernels) < `parallel` (hosted CPU worker pool). |
| `compat/` | Standalone `slhdsa-compat` adapter crate exposing RustCrypto's `slh-dsa` trait interface (`SigningKey`, `VerifyingKey`, PKCS#8/SPKI encodings) over `../rust`, with heap secret wiping (`ZeroizeOnDrop`). |
| `bench/` | Benchmark workspace comparing `rust/` and `compat/` against external C (FFI) and Rust implementations. Outside the verified library surface. |
| `vectors/` | NIST ACVP known-answer test (KAT) vectors for all twelve parameter sets. |
| `lean/` | Lean 4 workspace for the FIPS 205 specification (`Spec`), portable `default` refinement proofs (`Slhdsa`), constant-time proofs (`Ct`), `compat/` adapter proofs (`Facade`), and x86/platform modules (`Platform`, `Avx2`, `Shani`). |
| `lean-hw/` | Lean 4 workspace for the `hw-sha2` build: executable Arm instruction model (`Arm`), `hw-sha2` refinement and constant-time proofs (`Slhdsa`, `Ct`, `Facade`), plus architecture-specific, cached-signer, parallel-pool, and Apple Metal proof libraries. |
| `security/` | VCVio cryptographic security reductions for the portable build: single-set core (`Link`, `Reduction`, `E2E`, `Ideal`) and six SHA-2 set instantiations (`MLink`, `MReduction`, `ME2E`, `MIdeal`). |
| `security-hw/` | Lake wrapper workspace with no Lean source files of its own; compiles `security/` in place via `srcDir` against `lean-hw/`'s `Slhdsa` and `Arm` libraries so the same security bounds apply to `hw-sha2`. |
| `ct-evidence/` | Empirical constant-time harnesses and CI gates: static disassembly checks (`scripts/ci_disasm_gate.py`), Valgrind Timecop taint checks (`scripts/run_timecop_ci.sh`), and `dudect` timing suites (`ct-evidence/ci-ct/`). |
| `metal/`, `quantum/` | Apple Metal GPU kernels (proved in `lean-hw/Metal/`) and quantum-adversary bound integration checks. |
| `scripts/` | Extraction, proof-build, axiom-audit, and pinned per-component verification scripts (`check-*.py`, `check-*.sh`), plus `scripts/lean-headline-theorems.txt`. |
| `aeneas-patches/` | Local patches applied by `scripts/setup-aeneas.sh` and `scripts/setup-aeneas-lean.sh` on top of pinned upstream Aeneas (`0001-*.patch`..`0008-*.patch`). |

## Rust code and Aeneas boundaries

- **Keep `rust/`'s `default` build safe and Aeneas-translatable.** The `default` build must translate with zero opaque functions, zero custom axioms, and no `External` Lean files. Do not introduce `unsafe` into the portable `default` path. Prefer idiomatic Rust (`expect` over `unwrap`, `From` for lossless casts, `TryFrom` for narrowing casts, `as_chunks`, `first_chunk`, `chunks`/`chunks_exact`/`chunks_mut`/`chunks_exact_mut`, `zip`, `Option`/`Result` combinators — all modeled in `aeneas-patches/`; use plain operators for bounded arithmetic (proved in Lean), `checked_*().expect` for values that become output, and `saturating_*` only where clamping is the intended semantics). When idiomatic Rust hits a missing Aeneas stdlib model, add a self-contained patch under `aeneas-patches/` (see `aeneas-patches/README.md`) rather than working around it in `rust/`. Mutable-region iterators (`IterMut`, `ChunksMut`, `ChunksExactMut`) and their chained adapters (`enumerate`, `zip`, `take`, `skip`), nested shared-borrow loops (`&[&[u8]]`), scalar comparisons in `Bool` value position, and shadowed submodule calls are all supported via `aeneas-patches/`.
- **Follow standard RustCrypto and Decree ecosystem practices rather than inventing custom primitives.**
  - Use standard crates (`zeroize`, `subtle`/`ctutils`, and RustCrypto `signature`/`pkcs8`/`spki` traits) instead of hand-rolling secret-wiping or constant-time helpers. When Aeneas lacks a model for a standard crate primitive, extend `aeneas-patches/` rather than working around it with bespoke Rust code. Never write worse Rust code (clippy allows, manual counter loops, split-bool APIs, binary recursion, or flattened modules) to accommodate an Aeneas or Charon limitation — patch `.tools/aeneas` (and commit numbered patches in `aeneas-patches/`) instead, even when that requires substantial interpreter, extractor, or Lean stdlib work.
  - **Zeroization policy:** derive or implement `ZeroizeOnDrop` on secret key structs (including core `rust/` key types) and do not maintain bespoke stack-scrubbing helpers (`scrub_stack()`); compiler-level stack-temporary scrubbing is brittle and blocks register allocation (see [RustCrypto/meta#38](https://github.com/RustCrypto/meta/issues/38)); compiler-backed stack and register clearing at function boundaries is still pre-RFC ([Rust Internals #24796](https://internals.rust-lang.org/t/pre-pre-rfc-zeroize-on-return-for-function-boundary-zeroization/24796)), and should be adopted once available rather than emulated in library code.
  - **Explicit caller/callee invariants:** prefer compile-time and type-system enforcement (fixed-size arrays, sealed parameter-set types, `const` assertions) over runtime checks. Where slice or index bounds are guaranteed by a caller contract or Lean proof, use `.get(...).expect("<why it holds>")` / `.get_mut(...).expect("<why it holds>")` instead of silent `if let Some` skips or dummy `None => [0; N]` fallbacks — `.expect` fails loudly if an invariant is ever violated and gives Aeneas an explicit proof obligation in Lean.
  - **Misuse-resistant cryptographic APIs** (following [trailofbits/decree](https://github.com/trailofbits/decree)): bind domain/parameter context in types rather than untyped byte slices, use canonical encodings and typed errors instead of opaque booleans where callers distinguish failure modes, add `compile_fail` doctests for forbidden misuse, and keep public docs backed by executable doctests.
- **Assembly verification (`cargo-show-asm`) on perf-sensitive paths:** Whenever rewriting loops, indexing, slices, or invariants in hot code (`rust/src/sha256/`, `rust/src/sha512/`, `rust/src/shake256/`, `rust/src/wots.rs`, `rust/src/fors.rs`), inspect the generated assembly with `cargo asm --lib --features platform-sha2 --release <symbol>` against `main` to verify instruction counts do not regress and bounds checks / `core::panicking::*` / `slice_index_fail` calls are elided (prefer fixed-size arrays, `.as_chunks::<N>()`, and upfront contract assertions so LLVM proves bounds once outside the inner loop).
- **Feature tiers are nested, and end-to-end proof coverage follows the tier:**
  - `default`: portable pure Rust, fully proved in `lean/` and `security/`.
  - `hw-sha2`: opt-in AArch64 SHA-256 and SHA-512 intrinsic wrappers (`sha256::hw::arm`, `sha512::hw::arm`), left opaque during extraction and proved in `lean-hw/` and `security-hw/` against executable Lean `def` models in `lean-hw/Arm.lean` and `lean-hw/Slhdsa/{Types,Funs}External.lean`.
  - `platform-sha2` (enables `hw-sha2`): runtime-dispatched multi-platform SHA-2 and SHAKE kernels.
  - `parallel` (enables `platform-sha2`): hosted CPU worker pool for parallel tree signing.
  End-to-end functional, constant-time, and security proofs cover `default` and `hw-sha2`; targeted libraries in `lean/` and `lean-hw/` cover specific `platform-sha2`, cached-signer, parallel-pool, and Metal components.
- **Regenerate translations and check pinned extractions whenever extracted Rust changes:**
  - Run `./scripts/check-translations.sh` and commit updates to `lean/Slhdsa/{Funs,Types}.lean` (`scripts/extract.sh`), `lean-hw/Slhdsa/{Funs,Types}.lean` (`scripts/extract-hw.sh`), `lean/Ct/Funs.lean` and `lean-hw/Ct/Funs.lean` (`scripts/ct-gen.sh` / `scripts/ct-gen.sh hw`), and `lean/Facade/{Funs,Types}.lean` (`scripts/check-compat-proof.sh --extract`).
  - `check-translations.sh` covers only `Slhdsa`, `Ct`, and `Facade`. Standalone `scripts/check-*.py` gates (not run in CI) also pin byte-for-byte extractions for component proofs — for example, editing `rust/src/cache.rs` requires checking `scripts/check-cache-*.py` and updating affected `lean-hw/Cache*` files.
  - Never hand-edit generated files (Aeneas outputs, files with a `Generated by` header, or `security/` per-set files generated by `security/ME2E/gen/gen.py`, `security/scripts/gen_api_rom.py`, and `security/MReduction/gen/{gen,gen_exp,gen_res}.py`). In mixed hand-assembled program files (such as `*Program.lean`), keep extracted declarations verbatim as checked by their `scripts/check-*.py` gate.

## Rust testing standard

Tests in `rust/` and `compat/` cover four layers:

1. **Known-answer and standard vectors.** Verify every parameter set against NIST ACVP vectors (`vectors/`, `rust/tests/acvp.rs`) and inline `hex!` KATs for low-level primitives (hash compression, WOTS+, FORS, and XMSS).
2. **Differential tests against the real oracle.**
   - Compare every accelerated backend (`hw-sha2`, `platform-sha2`, `parallel`, and SIMD/Arm/x86 kernels) directly against the crate's **actual portable function** (expose a `pub(crate)` portable entry point when needed). Never copy-paste portable logic into a `#[cfg(test)]` module to serve as an oracle.
   - Compare `compat/` call-for-call against upstream RustCrypto `slh-dsa` (`compat/tests/dropin.rs`, `compat/tests/base_api.rs`) and verify byte-for-byte agreement in `rust/tests/rustcrypto.rs`.
3. **Property-based tests and minimized regressions.**
   - Use `proptest` (`rust/tests/proptest.rs`, `compat/tests/proptest.rs`) for arbitrary-input differential checks and algebraic/encoding invariants — including arbitrary FIPS 205 address (`Adrs`) fields (`layer`, `tree`, `type`, `keypair`, `word2`, `word3`), seeds, messages, contexts, and lengths across hash byte sizes `N ∈ {16, 24, 32}` (128-, 192-, and 256-bit parameter sets).
   - Pair every bug fix with a fast, deterministic regression test covering the exact boundary or counterexample that failed.
   - Keep heavy or experimental coverage-guided property/fuzzing harnesses (such as Datadog's `ephyra` or `cargo-fuzz`) in a standalone test crate outside `rust/Cargo.toml` so Charon/Aeneas extraction and crate manifests stay unaffected; port any counterexample they find back into a deterministic unit test.
4. **Negative, boundary, and zeroization checks.**
   - Test tampered messages, tampered signatures, wrong key/signature lengths, invalid DER/SPKI/PKCS#8 encodings, and oversized contexts (> 255 bytes), asserting the exact rejection or error variant.
   - Preserve both positive and negative controls in secret-wiping tests (`compat/tests/heap.rs`).

### Test style boundaries

| Write this | Avoid |
| --- | --- |
| Factor env or config parsing into a pure helper (`fn parse_filter(val: Option<&str>)`) and unit-test it directly. | Mutating process-global env (`std::env::set_var` / `remove_var`) or initializing `bench/` C/FFI harnesses inside a unit test (causes cross-test races and FFI flakiness). |
| Enforce key/buffer sizes via fixed-size arrays (`&[u8; N]`), `TryFrom` / `Result`, or `#[should_panic(expected = "...")]`. | Blanket `std::panic::catch_unwind` over FFI slice wrappers (swallows unrelated panics and hides real bugs). |
| Call the real `pub(crate)` portable implementation as the oracle and drive it with `proptest` over arbitrary inputs. | Copy-pasting portable algorithms into `mod tests` (can drift from production code) or probing only a small hardcoded table. |
| Standard Rust `#[test]` targets run by `cargo test` in CI. | Unwired bash scripts that `touch` tracked files or scrape `cargo build -vv` stdout (brittle and skipped by CI). |
| Explicit `#[cfg(target_arch = ...)]` / feature gates matched to CI runners that execute them (ARM64 and x86-64). | Silent no-op skips on unsupported CPUs without a CI job that actually executes the check. |

## Where to put Lean code and proofs

All four Lake workspaces (`lean/`, `lean-hw/`, `security/`, and `security-hw/`) share `leanprover/lean4:v4.36.0`. Place new Lean code in the narrowest directory/library that owns it:

| What you are adding or changing | Where it goes | Notes |
| --- | --- | --- |
| Pure FIPS 205 or hash specification (`Sha256`, `Sha512`, `Shake256`, `SlhDsa`, key invariants in `Keys`, spec soundness/completeness in `Correctness`) | `lean/Spec/` | Compiled in place by `lean-hw/`, `security/`, and `security-hw/` via Lake `srcDir = "../lean"`. Never duplicate spec files. |
| Portable `default` refinement proof | `lean/Slhdsa/Proofs/` | Export headline theorems in `lean/Slhdsa/{Theorems,ApiTheorems,EncodingTheorems,AdapterTheorems,Compat128}.lean` (`Compat128` proves the six-set SHA-2 spec matches the original 128s spec). |
| `hw-sha2` trusted intrinsic model (executable Arm instruction semantics) | `lean-hw/Arm.lean`, `lean-hw/Slhdsa/{Types,Funs}External.lean` | Scoped strictly to `sha256::hw::arm` and `sha512::hw::arm`; written as pure Lean `def`s (no `axiom`s), kept minimal, and validated by `lean-hw/ArmTest.lean` hardware vector checks. |
| `hw-sha2` refinement proof | `lean-hw/Slhdsa/Proofs/{Hw,Hw512}/` or build-specific bridges (`CompressTop`, `Compress512Top`, `ChainTop`, `InPlace`, `Platform`, `ShaNi`) | Generated files (`Funs.lean`, `Types.lean`), `*External.lean`, and hw bridges are real files in `lean-hw/`; most other shared files under `lean-hw/Slhdsa/` and `lean-hw/Ct/` are **symbolic links into `../lean/`**. Preserve symlinks, edit the target in `lean/`, and add a matching symlink in `lean-hw/` whenever adding a new shared file under `lean/Slhdsa/` or `lean/Ct/`. |
| Constant-time leakage proof | `lean/Ct/` (shared) and `lean/Ct/ModelBuild.lean` or `lean-hw/Ct/ModelBuild.lean` (build-specific primitives) | Regenerate `Ct/Funs.lean` with `scripts/ct-gen.sh` and `scripts/ct-gen.sh hw`. |
| `compat/` adapter proof | `lean/Facade/` | Regenerate adapter translation with `scripts/check-compat-proof.sh --extract`. |
| Platform, SIMD, cached-signer, parallel-pool, Metal, or compiled-binary proof | Dedicated library in `lean/` (`Platform`, `Avx2`, `Shani`) or `lean-hw/` (for example `Armwide`, `Cachepath`, `Parallel`, `Metal`) | Register the library in the workspace's `lakefile.toml`. Do not add new platform- or binary-specific witnesses into generic `lean/Spec/` files (existing `Apple*`/`Arm*` files there are legacy; leave them in place unless asked to move them). |
| VCVio cryptographic security reduction | `security/` (`Link`, `Reduction`, `E2E`, `Ideal`, `MLink`, `MReduction`, `ME2E`, `MIdeal`) | `security-hw/` compiles `security/` in place over `lean-hw/`; do not add Lean source files under `security-hw/`. Keep `Link`, `Reduction`, `E2E`, and `Ideal` free of `Spec`/`Slhdsa`/`M*` imports, and regenerate per-set `ME2E`/`MReduction` files with their `gen/` and `scripts/gen_api_rom.py` scripts. |

### Proof soundness and axiom audit

- **Zero escape hatches in audited libraries.** Do not use `sorry`, custom `axiom`, `native_decide`, or `bv_decide` in `lean/Spec`, `lean/Slhdsa`, `lean/Ct`, `lean-hw/Slhdsa`, `lean-hw/Arm.lean`, `lean-hw/Ct`, `security/`, or anything a headline theorem depends on. (Auxiliary `lean-hw/` libraries outside the audited headline closure have existing `bv_decide` bitvector proofs; do not remove them unasked, and do not introduce them into headline dependencies.)
- **Register every new `lean/` or `lean-hw/` headline theorem in `scripts/lean-headline-theorems.txt`** with one of three allowlist scopes (do not add `security/` theorems here; `check-lean-axioms.sh` loads only `Slhdsa.*` and `Ct.*`):
  - `common`: checked in both `lean` and `lean-hw` against `[propext, Classical.choice, Quot.sound]`.
  - `hw`: checked in `lean-hw` only (for `hw-sha2` / platform-specific headlines) against `[propext, Classical.choice, Quot.sound]`.
  - `hw-constructive`: checked in `lean-hw` against `[propext, Quot.sound]` only (for theorems proved constructively without `Classical.choice`).
- **Register every new `security/` headline theorem** in the `#print axioms` list of both `security/scripts/check.sh` and `security-hw/scripts/check.sh` (which enforces identical theorem lists across both builds).
- **Known elaboration traps.**
  - Equalities between programs over different worlds or bundles are closed by kernel-only `rfl`
    tactics (`krfl`/`kexact`, `qm_kernel_rfl`, `qtcr_kernel_rfl`). The elaborator's own `rfl` times
    out or overflows on these.
  - Statements whose type mentions an `IsQueryBoundP` of a closed key-structure program can make
    `whnf` evaluate the structure walk; the fixes used are `irreducible` wrappers and stating lemmas
    over a variable program with an equation hypothesis.
  - Changing a line count in `rust/src` before translated items changes the generated Lean (source
    positions) and forces a rebuild of all of `lean/`; comment edits that keep line counts do not.
  - `lean-hw` and `security-hw` compile files of `lean/` and `security/` in place; editing a shared
    file rebuilds three packages.
  - Tactics that bring `tbl ∈ support (sampleTable vp prims)` into the context (`rcases`/`cases`
    after `simp [mem_support_bind_iff]`, or `isQueryBoundP_bind` at `sampleTable`) make Lean loop
    at full CPU with no heartbeat error. Prove the step over an abstract `my : ProbComp β` and
    instantiate it with `exact`, giving function arguments explicitly (`support_joint_aux`,
    `run_aux`, `bound_aux` in `security/Reduction/ITSR.lean`; `bOpenPreWith` in `OpenPRE.lean`).
- **Build every module, not just default targets.** CI runs `./scripts/build-all-lean.sh lean` and `./scripts/build-all-lean.sh lean-hw`, followed by `./scripts/check-lean-axioms.sh lean` and `./scripts/check-lean-axioms.sh lean-hw`.

## Local verification and CI gates

Run the checks matching what you changed before opening or updating a PR:

- **Rust and adapter:**
  - `(cd rust && cargo test --release)`
  - `(cd rust && cargo test --release --features hw-sha2)`
  - `(cd rust && cargo test --release --features platform-sha2)`
  - `(cd rust && cargo test --release --features parallel)`
  - `(cd compat && cargo test --release)` (and `--no-default-features`, `--features hw-sha2`, `--features platform-sha2`)
- **Constant-time regression gates:**
  - `python3 ct-evidence/scripts/ci_disasm_gate.py` (static disassembly check)
  - `./ct-evidence/scripts/run_timecop_ci.sh` (Valgrind Memcheck taint check)
- **Translations:** `./scripts/check-translations.sh` (plus any matching `scripts/check-*.py` for touched component extractions)
- **Lean proofs and axiom audit:**
  - `./scripts/build-all-lean.sh lean && ./scripts/check-lean-axioms.sh lean`
  - `./scripts/build-all-lean.sh lean-hw && ./scripts/check-lean-axioms.sh lean-hw`
- **Security reductions:** `./security/scripts/check.sh` and `./security-hw/scripts/check.sh` (re-runs generators, checks root imports and `Spec` isolation, builds, scans forbidden tokens, and audits `#print axioms` — matching `.github/workflows/security.yml`)
- **Full repository check:** `./scripts/check.sh` (pass `full` to also run the slower executable Lean specification keygen and signing vector checks via `spectest`).

### Workflow and commit conventions

- **CI workflows** live in `.github/workflows/` (`rust.yml`, `proofs.yml`, `security.yml`, `translations.yml`, `constant-time.yml`, `scan-github-actions.yml`). Pin every third-party GitHub Action to a full 40-character commit SHA.
- **Cache safety:** Prefer `actions/cache/restore` on pull requests and `actions/cache/save` only on `push` to `main` so untrusted PR runs cannot poison shared build caches.
- **Commits and PRs:** Use Conventional Commits going forward (`feat(scope): ...`, `fix(scope): ...`, `ci: ...`, `docs: ...`). Keep commit messages, PR titles, descriptions, and comments strictly technical and focused on what the code does.
