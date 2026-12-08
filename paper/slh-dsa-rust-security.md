# Machine-checked security of a Rust implementation of SLH-DSA

*Draft. Sections 2–9 are outlined, not yet written; each outline names the files it will draw
on.*

## Abstract

We present a Rust implementation of SLH-DSA (FIPS 205) for all twelve pure-mode parameter sets
(six SHA-2, six SHAKE), and Lean 4 proofs that connect the code to security theorems about the
standard. The Rust crate is translated to Lean with Charon and Aeneas, and every exported
function of the translation is proved to compute a Lean transcription of FIPS 205. That
transcription is proved equal to the executable scheme of the VCVio library, so VCVio's
security theorems and our own apply to the Rust functions. There are five families of results.

- In the standard model, the strong and existential forging advantage at every set is at most
  a sum of twelve advantages of explicitly constructed adversaries against the hash-based
  primitives.
- In the random-oracle model, VCVio's bounds hold. At SLH-DSA-SHAKE-128s this gives 127 bits
  of strong unforgeability for the Rust functions.
- With SHA-256's compression function an ideal random table, SLH-DSA-SHA2-128s has closed
  numerical bounds.
- Against quantum forgers that ask for classical signatures, the advantage is at most 27 times
  a common bound on the twelve primitive adversaries.
- In the quantum random-oracle model, tracking an open VCVio pull request, the Rust
  SHAKE-128s functions fall below `2^-27`.

Every theorem depends only on Lean's three standard axioms, which a sweep over all of the
roughly 31,000 declarations enforces.

## 1. Introduction

SLH-DSA is the stateless hash-based signature scheme standardised as FIPS 205. Its security
rests on properties of hash functions alone, and it was standardised with security arguments
in several models: the standard model with multi-target properties of tweakable hashes, the
random-oracle model and the quantum random-oracle model. An implementation inherits those
arguments only if it computes the standard. For optimised code, with precomputed hash states,
batched FORS leaves and hardware SHA-2 paths, "computes the standard" is itself a claim that
needs proof.

This work makes that connection machine-checked, end to end. The claims are theorems about the
Rust functions: each statement names an extracted function (`sets.sha2_128s.slh_sign`,
`shake.slh.slh_verify`, …) and either describes its result or bounds a forger against the
scheme it computes. The models of the hash functions are stated explicitly in each theorem:
fixed SHA-2 or SHAKE256, a random oracle, an ideal compression function, or quantum access.

### Contributions

1. **Refinement.**
   - A Rust crate for the twelve pure-mode parameter sets, in a portable build and a `hw-sha2`
     build that uses the ARMv8 SHA-256 and SHA-512 instructions.
   - The Aeneas translation of each build is proved to compute FIPS 205 (`lean/Spec`) for every
     function the crate exports. The `hw-sha2` proof is relative to a Lean model of the
     instructions.
   - Sources: `lean/Slhdsa/Theorems.lean`, `ApiTheorems.lean`, `EncodingTheorems.lean`,
     `lean-hw/`, `STATUS.md`.
2. **The specification is VCVio's scheme.**
   - The transcription equals VCVio's executable SLH-DSA at each set. This covers key
     generation, signing and verification, internal and pure, at the byte level, with SHA-256,
     SHA-512, HMAC and MGF1 checked against VCVio's definitions (`security/MLink`).
   - For SHAKE, VCVio's SHAKE256 is the Rust refinement's (`MLink/KeccakEq.lean`).
3. **A standard-model reduction at every set.**
   - Strong and existential unforgeability under chosen-message attack are bounded by twelve
     primitive advantages, in the shape of Hülsing and Kudinov.
   - This is stated for the Rust functions and for the crate's public interface
     (`security/Reduction`, `MReduction`, `ME2E`).
4. **Numerical bounds in idealised models.**
   - Random-oracle bounds at every set (`ME2E/RomBounds.lean`).
   - VCVio's 127-bit theorem for the Rust SHAKE-128s functions (`ME2E/ShakeFips205.lean`).
   - Closed bounds for SHA2-128s with an ideal SHA-256 compression function (`security/Ideal`,
     `MIdeal`).
5. **Quantum forgers.**
   - A conditional theorem: the advantage is at most `27ε` when each of the twelve constructed
     primitive adversaries has advantage at most `ε`
     (`quantum/Integration/SlhDsaFixedPrimitiveWitness.lean`).
   - The quantum random-oracle bound of VCVio #1400, stated for the Rust SHAKE-128s functions
     (`tracking/vcvio-1400`).
6. **Generic results staged for VCVio**, importing only VCVio and Mathlib (staged separately for VCVio upstream):
   - multi-user strong unforgeability with and without adaptive corruptions;
   - transfer of SUF-CMA through partial message encodings and through key and signature
     encodings;
   - the BUFF properties (message binding, exclusive ownership) and their transfer.
7. **A checking discipline** for the claims, described in Section 8:
   - an axiom sweep over every declaration, not only the headlines;
   - a ban on kernel bypasses;
   - fixtures that restate headline statements in full;
   - definition-level audits of the reduction adversaries.

### What is not claimed

The twelve primitive advantages of the standard-model and quantum reductions are assumptions
about the fixed hash functions; no theorem says they are small. Nothing transfers a
random-oracle bound to SHA-2 or SHAKE256: that step is the random-oracle methodology. The games
are single-key and pure mode (multi-user forms are staged separately for VCVio upstream and the quantum
workspace). No theorem bounds running time. Constant-time properties are treated separately
(`lean/CT_STATUS.md`).

## 2. Background (outline)

- FIPS 205: WOTS+, XMSS, the hypertree, FORS, `H_msg` and `PRF_msg`; the tweakable hash and its
  addresses; SHA-2 versus SHAKE instantiations; pure mode and context strings.
- VCVio: `OracleComp`, `SignatureAlg`, SUF-CMA and EUF-CMA games, `ProbCompRuntime`, the
  random-oracle runtime, the HashSig SLH-DSA development.
- Charon and Aeneas: the translation, its `Result` monad, `WP.spec` triples.

## 3. The implementation (outline)

- One crate generic in `N` (hash length) with runtime `Params`; why (`STATUS.md`, "Design, and
  why").
- Optimisations that the proofs must cover: seed-state precomputation, `chain_blocks`, FORS
  batches and joint climbing, in-place `H_msg`, stack HMAC key blocks, hardware SHA-2.

## 4. Refinement proofs (outline)

- From the translation to `lean/Spec`: proof structure and size, the headline theorems (206 in the four headline files of `lean/Slhdsa`),
  never-panic statements, the adapter (`lean/Slhdsa/Proofs`, `AdapterTheorems.lean`).
- The `hw-sha2` build: the instruction model, the chain kernel generic in `N`, the guards.
- The specification against VCVio (`MLink`): SHA-2 functions, HMAC, MGF1, SHAKE256 by
  `KeccakEq`.

## 5. Standard-model security (outline)

- The twelve games (PRF, PRF_msg, ITSR of `H_msg`, DSPR/SPR at FORS leaves, SPR of
  `F`/`H`/`T_len`/`T_k`, UD/PRE/SPR along WOTS chains) and the reduction
  (`security/Reduction`, `REDUCTION_STATUS.md`).
- Instantiation at six sets and attachment to the Rust and API functions
  (`MReduction`, `ME2E`), resources with numerals.
- Chosen `opt_rand` signing and the VCVio patch it needs (`security/vcvio-patches`).

## 6. Idealised models (outline)

- Random-oracle bounds at every set (`ME2E/RomBounds.lean`, `ME2E/PureRom.lean`), the encoding
  transfers that carry them to the byte interface (`Upstream/SignatureAlg/{Guarded,Coded}`).
- SHAKE: the realisation identities and the 127-bit theorem (`ME2E/ShakeFips205.lean`,
  `ShakeAllSets.lean`).
- The ideal compression function for SHA2-128s and 128f: the twelve terms bounded in the
  adversary's queries, the closed table (`security/Ideal`, `IDEAL_STATUS.md`, `MIdeal`).

## 7. Quantum forgers (outline)

- The quantum EUF-CMA and SUF-CMA games with classical signing; the `27ε` theorem and its
  bit-security form (`quantum/`, `reports/Post-quantum security claim.md`).
- The quantum random-oracle bound of VCVio #1400 and the tracking package
  (`tracking/vcvio-1400`).

## 8. How the claims are checked (outline)

- `security/scripts/check.sh`: generators, forbidden tokens, `#print axioms` on 297 headlines,
  the axiom sweep, the kernel-bypass ban, `Fixtures.lean`, the definition-level audits.
- The VCVio pin (`vcvio.rev`, `scripts/check-vcvio-pin.sh`) and the staged library's import
  rule (`security/scripts/check-upstream.sh`).
- The `hw-sha2` workspace (`security-hw`) re-checking the same statements.

## 9. Related work and limitations (outline)

- Hülsing–Kudinov (ePrint 2022/346), its EasyCrypt formalisation (ePrint 2024/910), VCVio's
  HashSig development, BUFF (Cremers et al., S&P 2021), other verified SLH-DSA and SPHINCS+
  work.
- Limits: the assumptions behind the twelve terms, single key and pure mode in the headline
  games, no running-time statements, the trust base (Lean kernel, Charon/Aeneas, the
  instruction model for `hw-sha2`).
