# Tracking VCVio #1400

[VCVio #1400](https://github.com/Verified-zkEVM/VCVio/pull/1400) proves quantum strong
unforgeability of SLH-DSA-SHAKE-128s: `slhDsa_qrom_sufCma_27` says the advantage is below `2^-27` for
an adversary that makes up to `2^48` direct hash calls and `2^64` signing requests. This package
builds our sources against that pull request's head (`vcvio.rev`), which is not the VCVio of
`../../vcvio.rev`. It states the bound for the Rust functions:
`ShakeSecurity.Fips205.rust_shake128s_qrom_sufCma_27` in `Tracking/QuantumShake128s.lean`.

- **The bound:** it is #1400's, about `FIPS205.scheme` with an ideal oracle.
- **The identities:** they are `../../security/ME2E/ShakeFips205.lean`'s. They show that with SHAKE256 as the oracle, `FIPS205.scheme` is the extracted Rust key generation, signing and verification.
- **The connection:** as for the classical `rust_shake128s_sufCma_127`, the step from the ideal oracle to SHAKE256 is the random-oracle heuristic.

Only `Tracking/` is new source. `Spec`, `Slhdsa`, `Link`, `Reduction`, `E2E`, `Ideal`, `MLink`,
`MReduction` and `ME2E` are compiled in place from `../../lean` and `../../security` into this
package's own `.lake`, so the main build is not touched. Both VCVio commits use the same Mathlib.

```
scripts/setup.sh   # clone vcvio.rev into ../../.tools/VCVio-1400, get the Mathlib cache
scripts/check.sh   # pin, build, forbidden tokens, #print axioms of the two headlines
```

When #1400 merges, the theorem can move into `../../security` with the main pin bump, and this
package can be deleted.
