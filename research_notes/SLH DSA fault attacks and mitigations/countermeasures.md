# Countermeasures against grafting-tree fault attacks on SPHINCS+ / SLH-DSA (state as of December 2026)

Reading notes for the report writer:

- "Primary" means I read the full text of the paper or standard (PDF text extraction). "Abstract only" and "secondary" are marked inline.
- Exponents: several numbers below are powers of two that I re-typed from PDF text where superscripts were flattened (e.g. "227" in the PDF text is 2^27). I have written them as 2^x.
- Paper names used below: CMP18 = Castelnovi–Martinelli–Prest; GKPM18 = Genêt–Kannwischer–Pelletier–McLauchlan; ALCZ20 = Amiet–Leuenberger–Curiger–Zbinden; Gen23 = Genêt TCHES 2023; Li26 = Li et al. TCHES 2026(3); SLasH = Boy et al. arXiv 2509.13048.
- Section numbers given for SLasH-DSA are approximate (two-column text extraction); quotes are exact.
- The DSD 2020 paper by Amiet et al. is actually titled "FPGA-based SPHINCS+ Implementations: Mind the Glitch". ePrint 2020/1307 is an unrelated paper; do not cite that number for it.

## 1. Genêt, "On Protecting SPHINCS+ Against Fault Attacks" (TCHES 2023(2), ePrint 2023/042): countermeasures analysed, residual risk, overhead, recommendation

### Takeaway
Genêt analyses the two mechanisms in the SPHINCS+ specification (randomized signing, verify-after-sign) and two caching strategies (static layer caching, dynamic branch caching) and finds all four inadequate. The only thing the paper endorses is redundancy (recompute the signature, ideally with different implementations, abort on mismatch), at a cost of at least 2x signing time.

### Cited Findings

Summary matrix across all sources (details and citations in the sections that follow):

| Mitigation | What it does | Fault model it defeats | Cost (paper numbers) | Known bypass / weakness | Deployed? |
|---|---|---|---|---|---|
| Verify-after-sign | Run SLH-DSA verify on the output before release | Only faults that give a non-verifiable signature (roughly 5–14% of random hash faults per Gen23 Table 4) | One verification (cheap) | 86–95% of random single hash faults still verify; check itself can be skipped | Not found in any library source I checked |
| Hedged / randomized signing | Fresh `addrnd` so same message takes a different hypertree path | Raises query count; does not prevent | None | Top-layer W-OTS+ still collides after 2^3–2^9 queries; SLasH forged randomized mode after 8 h vs 1 h deterministic | Default in FIPS 205 |
| Static layer caching (Gravity-SPHINCS, Gen23 §5.1) | Precompute and store all W-OTS+ signatures and public keys of top c layers | Faults in the cached layers | 128s: 1.43e5 B (c=1), 3.68e7 B (c=2), 9.43e9 B (c=3); faster signing | P(exploitable) stays 0.82–0.95 for c ≤ 3; attacker moves one layer down (2^10 queries in Gen23 experiment); a fault below the cache is silently signed | No |
| Dynamic branch caching (Gen23 §5.2) | Cache W-OTS+ signatures as they are produced, fixed-size cache per layer | Recomputation of cached instances | 128s: 8.14e5 B for 2/3 of top layer | Cache misses unavoidable: 2^8.6–2^12 queries to force a recomputation at N=2^9; 2^9 queries broke 256s with 2/3 of a layer cached | No |
| OTS caching in stateful XMSS^MT / HSS | Sign each tree root once and store it | Grafting attack entirely | One OTS per layer | A corrupted cached signature disables the scheme (availability only) | Mandated by NIST SP 800-208 |
| Full duplicate signing and compare | Sign r times, compare, release only on match | Up to r−1 independent faults | ≥2x time (software) or 2x area (hardware) | Identical fault in both runs; skipped comparison; common-mode corruption of stored inputs | ALCZ20 FPGA prototype only; recommended by RFC 9814 / RFC 9909 |
| Subtree-root-only redundancy | Recompute and compare each XMSS root before the upper W-OTS+ signs it | Faults in tree computation | CMP18: redundancy "must be checked for each of the roots of a Merkle sub-tree" | Same as above; no measured overhead published | No |
| RESN (Kermani et al.) | Recompute Merkle trees with swapped nodes plus fault-detecting hash | Faults inside tree hashing | Sequential recomputation time | Does not cover every vulnerable instruction (GKPM18); leaves the root computation (CMP18) | No |
| SRCC (Li26) | Store subtree roots (plus two children and W-OTS+ public key) of top c layers; compare computed root before signing | Faults in cached layers, with detection | 16 MB (128s, c=2) vs 144 MB for W-OTS+ caching by Li26's count; fewer hash calls | Uncached layers remain; injection rate only drops 16.2% → 11.6–12.4% | Research only; output stays FIPS 205 compatible |
| WOTS+CS (Li26) | Split message into segments with separate checksums | Lowers forgery probability after key reuse | +1 to +5 W-OTS+ blocks (longer signature) | Does not prevent reuse; changes the algorithm | Not FIPS 205 compatible |
| Hardware fault-detecting hash ("Impeccable Keccak") | Redundantly encoded SHA-3 core | Up to 3-bit errors in the hash | 3.2x resources (as reported by Li26) | Only covers the hash function | Research only |

Attack baseline in Gen23:

- Fault model is a random corruption of the output of any hash call; the paper counts hash calls to derive what share of faults is exploitable and what share still verifies — [Gen23 §4.1](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Table 4, probability a random single fault is exploitable / still verifiable: 128s 0.9326 / 0.9306; 128f 0.9669 / 0.8857; 192s 0.9527 / 0.9513; 192f 0.9613 / 0.8576; 256s 0.9162 / 0.9138; 256f 0.9553 / 0.9095 — [Gen23 Table 4](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- The paper shows the attack works "even if the adversary has collected two non-verifiable faulty signatures of the same W-OTS+ keypair", i.e. any mix of valid and faulty signatures — [Gen23 §1.1](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- One-fault model: expected valid signatures needed to find the partner of one faulty signature is E(Mv) = N = 2^(h − h'·l*), the number of W-OTS+ key pairs on the faulted layer. For the top layer this is 2^3 for 128f and 192f, 2^4 for 256f, 2^8 for 192s and 256s — [Gen23 §4.2, Table 5](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Multiple-fault model: two faulty signatures on the same key pair suffice, so collection is a birthday problem over N — [Gen23 §4.3](https://tches.iacr.org/index.php/TCHES/article/view/10278)

Countermeasure 1, randomized signing (specification mechanism):

- "the number of queries required to circumvent the first mechanism is on average within the limit of 2^64 signatures established by NIST" for all parameter sets — [Gen23 §1.1](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Conclusion: "Unless an adversary can query the signature for any message, randomized signing may be disabled as such measure is not a reliable way to prevent the fault attack." — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)

Countermeasure 2, verification after signing (specification mechanism):

- "the probability is very high that a random faulty signature is still verifiable, defeating thus the second mechanism" — [Gen23 §1.1](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Conclusion: "Verification, on the other hand, is still recommended as non-verifiability (even though unlikely) implies the occurrence of a fault." — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)

Countermeasure 3, caching layers (static, from Gravity-SPHINCS):

- Stores all W-OTS+ signatures and public keys for the top c layers; the cache is static and can be added to the public key. Key generation cost grows by a factor (2^(ch'+h') − 1)/(2^h' − 1); signing saves c × 2^h' (ℓ_W + 1) hash calls — [Gen23 §5.1](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Table 9, P(exploitable) for c = 1, 2, 3, 4, …, d−1: 128s 0.8972, 0.8591, 0.8179, 0.7733, …, 0.6141; 128f 0.9505, 0.9335, 0.9158, 0.8975, …, 0.5076; 192s 0.9287, 0.9034, 0.8767, 0.8486, …, 0.7539; 192f 0.9420, 0.9218, 0.9007, 0.8787, …, 0.2625; 256s 0.8711, 0.8216, 0.7670, 0.7066, …, 0.4784; 256f 0.9327, 0.9090, 0.8840, 0.8578, …, 0.3864. Only c = d gives 0 — [Gen23 Table 9](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Table 10, memory in bytes for c = 1, 2, 3, 4: 128s 1.43e5, 3.68e7, 9.43e9, 2.41e12; 128f 4.48e3, 4.03e4, 3.27e5, 2.62e6; 192s 3.13e5, 8.05e7, 2.06e10, 5.28e12; 192f 9.79e3, 8.81e4, 7.15e5, 5.73e6; 256s 5.49e5, 1.41e8, 3.61e10, 9.24e12; 256f 3.43e4, 5.83e5, 9.36e6, 1.50e8. Caching everything (c = d) needs about 1e21–7e23 bytes — [Gen23 Table 10](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- "the memory requirements for this countermeasure blows up very early and that only the first few top layers can be cached in practice" — [Gen23 §5.1](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Experiment 1 (SPHINCS+-shake-256s-robust, ChipWhisperer clock glitch, top layer assumed cached = 0.55 MB of ROM, attack on layer l* = 6): "as few as 2^10 signature queries with a fault probability of ≈ 1/3 are enough to compromise at least one W-OTS+ and, therefore, mount a SPHINCS+ universal forgery". Best grafting probability averaged 2^−35.7 — [Gen23 §6.2, Table 15](https://tches.iacr.org/index.php/TCHES/article/view/10278)

Countermeasure 4, caching branches (dynamic):

- Each layer gets a cache of C_l W-OTS+ signatures and public keys, filled as signatures are produced — [Gen23 §5.2](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Table 11, P(exploitable) when 2/3 of the top 1, 2, 3, 4 layers' branches are cached: 128s 0.9292, 0.9238, 0.9174, 0.9098; 128f 0.9647, 0.9634, 0.9620, 0.9605; 256s 0.9111, 0.9023, 0.8917, 0.8785. Even at 2/3 of all 2^(dh') branches it only falls to about 0.31–0.32 — [Gen23 Table 11](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Table 12, expected queries until some W-OTS+ is recomputed (two cache misses for the same instance), for a layer of N signatures and cache sizes N/2, 2N/3, 3N/4, N−1: N=2^3: 2^3.53, 2^4.30, 2^4.30, 2^4.89; N=2^4: 2^4.26, 2^4.85, 2^5.07, 2^6.13; N=2^6: 2^5.89, 2^6.49, 2^6.78, 2^8.52; N=2^8: 2^7.69, 2^8.31, 2^8.63, 2^10.83; N=2^9: 2^8.63, 2^9.26, 2^9.58, 2^11.97. "the recomputation of a W-OTS+ signature can be triggered with very few queries" — [Gen23 Table 12](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Table 13, memory in bytes to cache 2/3 of the top 1, 2, 3, 4 layers: 128s 8.14e5, 1.82e8, 4.00e10, 8.53e12; 128f 7.14e4, 4.91e5, 3.71e6, 2.80e7; 256s 3.02e6, 6.77e8, 1.49e11, 3.17e13 — [Gen23 Table 13](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Experiment 2 (256s-robust, top layer l* = 7, 171 of 256 branches cached): mean 318.6 queries before the first recomputation, 14.1 compromised W-OTS+ on average, best grafting probability 2^−30.4. "despite the fact that two thirds of the attacked layer are cached, as few as 2^9 signature queries with a fault probability of ≈ 1/3 are enough to compromise at least one W-OTS+" — [Gen23 §6.3, Tables 16–17](https://tches.iacr.org/index.php/TCHES/article/view/10278)

Final recommendation and key quotes:

- "SPHINCS+ is extremely sensitive to any kinds of faults, that no other current solution apart from redundancy effectively protects SPHINCS+ against fault attacks, and so that all real-world deployments of SPHINCS+ are recommended to implement redundancy checks to mitigate the risk." — [Gen23 §1.1](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- "the effectiveness of countermeasures based on caching both layers and branches has been shown to be underwhelming" — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- "a single unconstrained corruption of almost any computation has a catastrophic impact on the security guarantees of all SPHINCS+ parameters sets. This amounts to millions of hash function calls that need to be carried out faultlessly in order to sign a single message" — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- "Redundancy consists of recomputing a same signature multiple times (ideally, with different implementations) and abort the procedure in case a mismatch is detected. Even though parallelizable, this solution at least doubles the signing time" — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- "the results of this paper urge all real-world deployments of SPHINCS+ to come with redundancy checks, even if the use case is not prone to faults (such as, e.g., with firmware updates)" — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Hardware-level protection "would require fault-protection mechanisms not only in the hash function implementation, but also in the other subroutines of the scheme, as well as in the device memory" — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Natural faults are in scope: the paper cites 25,000–70,000 DRAM errors per billion device hours per Mbit (Google 2009 fleet) and says "with long enough deployments of SPHINCS+ on standard computers, the fault attack is eventually going to affect real-world users" — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Future-work wish list: replace one-time signatures with "one-message signatures"; make faulty signatures always non-verifiable so verify-after-sign becomes sufficient; "fault-resilient" designs that hinder the forgery step — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)

### Inferences
- Gen23 does not separately analyse "recompute only the top layers" or "recompute only subtree roots" as a redundancy variant. Its redundancy recommendation is whole-signature recomputation; partial redundancy appears only in CMP18 (per-root checks) and in later work.
- Gen23 gives no measured overhead for redundancy, only the "at least doubles" statement.
- The caching analysis implies a general rule: any partial protection that leaves a layer exposed moves the attack down one layer, costing the attacker a factor of about 2^h' in queries in the one-fault model, or about 2^(h'/2) in the faulty-pair birthday model.

### Gaps
- For 128s the Gen23 Table 10 value for c = 1 (1.43e5 B) is about half of what C(ℓ+1)n gives with h' = 9, ℓ = 35, n = 16 (about 2.9e5 B), and Li26 quotes 144 MB for two cached layers where Gen23 Table 10 says 3.68e7 B. I could not reconcile these; the two papers may count different things. Treat storage numbers as order-of-magnitude.
- Table 5's "s" rows were partly garbled in extraction; I only report the top-layer values I could read unambiguously.

## 2. Li et al., "Fault Attack Countermeasures for SPHINCS+: WOTS+ with Checksum Segmentation and Subtree Root Children Caching" (TCHES 2026(3))

### Takeaway
Two techniques from a China Agricultural University / CEC Huada Electronic Design team: SRCC (store and compare subtree roots for the top layers; implementation-only, FIPS 205 output unchanged) and WOTS+CS (a modified checksum that makes a reused W-OTS+ key harder to forge with; an algorithm change that is not FIPS 205 compatible). Neither removes the attack: by the paper's own table SRCC yields the same query cost as Genêt's W-OTS+ caching with about 9–17x less storage.

### Cited Findings
- Authors: Yan Li, Tianlong Yan, Gechen Liu, Hao Wen, Yiming Xue (China Agricultural University, Beijing); Shuang Yao, Ningning He (CEC Huada Electronic Design Co., Ltd., Beijing). TCHES Vol. 2026 No. 3, pp. 1–23, DOI 10.46586/tches.v2026.i3.1-23. Received 2026-01-15, accepted 2026-04-15, published 2026-07-17 — [Li26](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- Listed in the CHES 2026 programme (secondary: search result summary of the programme page) — [CHES 2026 program](https://ches.iacr.org/2026/program.php)
- The paper splits a complete attack into three phases: fault injection, signature acquisition, signature forgery. SRCC targets phase 1, WOTS+CS targets phase 3 — [Li26 §1, §5.1](https://tches.iacr.org/index.php/TCHES/article/view/13073)

WOTS+CS:

- New analysis with generating functions computes exact post-reuse security of W-OTS+; it finds a bimodal distribution when the checksum's most significant block can take only two values — [Li26 abstract, §3](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- WOTS+CS "modifies the checksum mechanism by dividing the message into segments, with each segment having its own checksum" — [Li26 §1](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- Table 5, average post-reuse security in bits (W-OTS+ → WOTS+CS) and total block count: n=128: 18.4 → 24.9, 35 → 36 blocks; n=192: 35.6 → 37.3, 51 → 54 blocks; n=256: 35.4 → 49.8, 67 → 72 blocks (w = 16) — [Li26 Table 5](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- Abstract states the 256-bit security floor rises "from 34.9 to 49.8 bits" — [Li26 abstract](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- Cost: "a slight increase in signature length" — [Li26 §5.1](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- Compatibility: "because WOTS+CS structurally modifies the checksum algorithm to enhance security, it represents an algorithmic change and would thus require updated KATs for standardization" — [Li26 §4.2](https://tches.iacr.org/index.php/TCHES/article/view/13073)

SRCC:

- Idea: "if we store the subtree roots during the key generation and compare the computed root with the stored one during signing, then a mismatch would indicate a fault attack, which requires re-computation" — [Li26 §4.2](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- It also stores each root's two children and the corresponding W-OTS+ public key, which saves hash calls during authentication-path computation; "in memory-constrained devices, one can choose to store only the subtree roots to achieve the exact same security guarantees" — [Li26 §4.2](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- Storage is 4n(2^h' + 2^(2h') + … + 2^(ch')) bytes for c cached layers; for 128s with c = 1 that is 4 × 2^9 × 16 = 32 KB — [Li26 §4.2, §5.2](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- Claimed difference from Genêt's cache: with W-OTS+ caching, "even if the subtree root is corrupted, the signer still uses the cached WOTS+ signature to sign the incorrect subtree root. This leads to a faulty SPHINCS+ signature that cannot be verified. However, the signer is not aware of it. Instead, our method can detect the fault injected to the cached layers and automatically correct it" — [Li26 §4.2](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- Compatibility: "Since SRCC is strictly an implementation-level optimization that caches intermediate values without altering the cryptographic outputs, it maintains full KAT compatibility with standard SPHINCS+." — [Li26 §4.2](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- "It is impractical to implement SRCC across all subtrees in SPHINCS+ (approximately 2^65 subtrees), meaning it can only be applied to some layers." — [Li26 §5.1](https://tches.iacr.org/index.php/TCHES/article/view/13073)

Experiment and comparison:

- ChipWhisperer clock glitch on sphincs+-shake-128f-simple at random times during one XMSS layer (about 28 s per layer on the target), 5 trials × 1,024 signatures: on average 166 faulty-root signatures per trial, "a 16.2% probability of a successful attack when initiated at a random time during an XMSS signature at a single layer" — [Li26 §5.1, Table 6](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- Table 7 (injection rate / signature queries / forgery probability / storage / cached layers):
  - 128s: ours 11.6%, 2^27, 1/2^25, 16 MB, 2 layers; W-OTS+ cache [Gen23] 11.6%, 2^27, 1/2^18, 144 MB; unprotected 16.2%, 2^9, 1/2^18
  - 128f: ours 11.8%, 2^21, 1/2^25, 18 MB, 6 layers; W-OTS+ cache 11.8%, 2^21, 1/2^18, 164 MB; unprotected 16.2%, 2^3, 1/2^18
  - 192s: ours 11.6%, 2^27, 1/2^37, 24 MB, 2 layers; W-OTS+ cache 1/2^36, 312 MB; unprotected 2^9, 1/2^36
  - 192f: ours 11.8%, 2^21, 1/2^37, 27 MB, 6 layers; W-OTS+ cache 356 MB; unprotected 2^3
  - 256s: ours 12.2%, 2^24, 1/2^50, 8 MB, 2 layers; W-OTS+ cache 1/2^35, 136 MB; unprotected 2^8, 1/2^35
  - 256f: ours 12.4%, 2^20, 1/2^50, 8 MB, 4 layers; W-OTS+ cache 145 MB; unprotected 2^4
  — [Li26 Table 7](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- The protected injection rate is a calculation, not a measurement: "the probability becomes 16.2% × (5/7) ≈ 11.6%" for 128s — [Li26 §5.2](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- "While the caching countermeasure by Genêt [Gen23] also achieves this level of query complexity, our SRCC attains this delay with a reduced memory footprint (e.g., requiring 16 MB instead of 144 MB in the 128s setting)." — [Li26 §5.3](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- The paper's security argument is practical, not absolute: the extra queries turn "a sub-second attack into one requiring days or months of continuous operation", which the authors say is detectable, and "2^50 computations are theoretically achievable offline" — [Li26 §5.3](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- How Li26 rates alternatives: redundancy checking [ALCZ20] gives "a substantial increase in signing time"; Impeccable Keccak (Gavrilan et al. 2024) "demands 3.2 times the resources of the original implementation and can only detect errors of 3 bits or less"; W-OTS+ caching "mitigates fault attacks at the expense of memory consumption" — [Li26 §1, §2.2](https://tches.iacr.org/index.php/TCHES/article/view/13073)

### Inferences
- Li26's query figures (2^20–2^27) are one-fault-model averages (find the valid partner of one faulty signature). Gen23 showed that with many faulty signatures the birthday bound applies; Gen23's own experiment broke the layer below a cached top layer of 256s with about 2^10 queries. Li26's figures therefore overstate the attacker's cost when faults are cheap and repeatable. This is my inference from combining the two papers; Li26 does not discuss it.
- SRCC protects against faults in computation of cached-layer roots but, as described, the stored roots themselves are a persistent target: the paper stores them in ROM in its model. A corrupted stored root would cause detection and denial of service rather than key reuse, provided the comparison is the gate. The paper does not analyse faults on the comparison or the cache.
- SRCC is the only published caching-style countermeasure that is both drop-in compatible with FIPS 205 and detects (rather than silently signs) a fault in the protected layers.
- For a server-class deployment, 8–27 MB of static per-key storage is trivial; the limit is that only the top 2–6 layers are covered.

### Gaps
- I found no ePrint version of Li26 (a title search returned only the TCHES page). The TCHES site itself blocked automated fetches; I read the PDF from the publisher's mirror host.
- No signing-time measurements for SRCC are given, only hash-call-count formulas.
- No independent analysis or attack on SRCC / WOTS+CS found as of December 2026.

## 3. Countermeasures in CMP18, GKPM18, ALCZ20 and SLasH-DSA

### Takeaway
All four converge on redundancy as the only general defence and all four say verify-after-sign fails. CMP18 found no scheme-specific fix; GKPM18 adds that OTS caching fully fixes stateful schemes but not stateless ones; ALCZ20 shows only full duplication of the co-processor gave full coverage (2x area); SLasH repeats Genêt's ranking and adds that Rowhammer mitigations are individually insufficient.

### Cited Findings

CMP18 (Castelnovi, Martinelli, Prest; PQCrypto 2018; ePrint 2018/102), §3.4:

- "Generic countermeasures such as making the signature computation redundant can complicate our attack, but they may incur a significant overhead (for redundancy, a factor 2 in time and space)." — [CMP18 §3.4](https://eprint.iacr.org/2018/102)
- "a simple verification of the signature would not be efficient in our case as the attack provides valid signatures. Moreover, only a small part of the execution will be faulted and thus the redundancy must be checked for each of the roots of a Merkle sub-tree." — [CMP18 §3.4](https://eprint.iacr.org/2018/102)
- "redundant computation is an efficient way to significantly constrain the attacker to a more powerful model as the fault should be exactly replicable on both executions" — [CMP18 §3.4](https://eprint.iacr.org/2018/102)
- On RESN (Recomputing with Swapped Nodes, Mozaffari Kermani et al.): it "limits the fault to targeting only the computation of the root of the Merkle tree as any other faulted hash computation would be detected", and in that case "the faulted signature will not be a valid one anymore and the result could be verified with an additional overcost" — [CMP18 §3.4](https://eprint.iacr.org/2018/102)
- Rejected idea: deriving the few-time-signature index from public values would stop the attack but "the cure would be worse than the disease" because index multi-collisions give universal forgery without faults — [CMP18 §3.4](https://eprint.iacr.org/2018/102)
- Ideal but impractical: link hypertree layers so any fault yields an invalid signature; this would need "the whole hyper-tree … recomputed for each signature" — [CMP18 §3.4](https://eprint.iacr.org/2018/102)
- Conclusion: "While our attack can be thwarted by generic (but possibly costly) countermeasures against fault attacks, we did not find any specific countermeasure." — [CMP18 §4](https://eprint.iacr.org/2018/102)

GKPM18 (Genêt, Kannwischer, Pelletier, McLauchlan; ePrint 2018/674), §4:

- "there is no way of implementing the scheme that prevents the attack, besides caching every OTS" — [GKPM18 §4](https://eprint.iacr.org/2018/674)
- Stateful schemes: "the cache only needs to store one OTS per layer of subtrees, and refresh them each time the signing algorithm discovers a new subtree. If a corruption occurs on a subtree while its signature is being cached, the adversary learns nothing about the secret key. However, the scheme would be disabled, as the cached OTS will always be wrong." — [GKPM18 §4](https://eprint.iacr.org/2018/674)
- Stateless: Gravity-SPHINCS's top-subtree caching "also happens to mitigate the attack. This technique is however not totally effective, as the attacker can still work around the cache to obtain faulty signatures." — [GKPM18 §4](https://eprint.iacr.org/2018/674)
- Redundancy: "All the vulnerable instructions could be recomputed several times and compared to each other, so a mismatch can be detected or the majority of the same result can be taken. These recomputations could be done by different hardware modules, so obtaining the same fault is unlikely." — [GKPM18 §4](https://eprint.iacr.org/2018/674)
- "faulty signatures still verify as valid signatures in the majority of cases. Thus, verifying after signing is not an effective way of detecting faults." — [GKPM18 §4](https://eprint.iacr.org/2018/674)
- RESN "does not cover every aspect of the fault attack, as other vulnerable instructions need to be taken care of" — [GKPM18 §4](https://eprint.iacr.org/2018/674)
- Conclusion: "the lack of definitive countermeasure discourages embedded implementation" — [GKPM18 §5](https://eprint.iacr.org/2018/674)

ALCZ20 (Amiet, Leuenberger, Curiger, Zbinden, "FPGA-based SPHINCS+ Implementations: Mind the Glitch", DSD 2020), §V.C:

- Attack on their own FPGA core with supply-voltage glitches: about 74 faulty signatures to get a full W-OTS+ private key, in about 70 seconds — [ALCZ20 §V.B](https://www.ost.ch/fileadmin/dateiliste/3_forschung_dienstleistung/institute/imes/publikationen/2020_fpga-based_sphincsplus_implementations_-_mind_the_glitch.pdf)
- "A sign-then-verify function does therefore not detect a successful fault attack." — [ALCZ20 §V.A](https://www.ost.ch/fileadmin/dateiliste/3_forschung_dienstleistung/institute/imes/publikationen/2020_fpga-based_sphincsplus_implementations_-_mind_the_glitch.pdf)
- Partial duplication fails: "If only the SHAKE core is instantiated twice, 20 % fault coverage is reached in our setup (concerning supply voltage glitches). Duplicating other blocks, such as RAMs or the control unit, does not provide notable fault coverage. Only if the full SPHINCS+ co-processor is instantiated twice, full fault coverage is reached." — [ALCZ20 §V.C](https://www.ost.ch/fileadmin/dateiliste/3_forschung_dienstleistung/institute/imes/publikationen/2020_fpga-based_sphincsplus_implementations_-_mind_the_glitch.pdf)
- Why it works against a global glitch: "Both cores are placed and routed in different regions within the FPGA. A supply-voltage glitch attack will most probably affect both cores, but it is highly unlikely that exactly the same bit-flip will occur. By delaying one of the cores by a few clock cycles, it is even more difficult for an attacker to provoke the same processing error on both cores." — [ALCZ20 §V.C](https://www.ost.ch/fileadmin/dateiliste/3_forschung_dienstleistung/institute/imes/publikationen/2020_fpga-based_sphincsplus_implementations_-_mind_the_glitch.pdf)
- Cost: "This successful countermeasure comes at the price of doubling the required resources in the FPGA." Baseline core is roughly 50,000 LUTs and 75,000 FFs — [ALCZ20 §V.C, §VI](https://www.ost.ch/fileadmin/dateiliste/3_forschung_dienstleistung/institute/imes/publikationen/2020_fpga-based_sphincsplus_implementations_-_mind_the_glitch.pdf)
- Alternatives rated: RESN "could be applied … but the signing time would increase due to the sequentially executed, redundant calculations"; a dedicated fault-detection sensor "may be the best choice for a specific instantiation" but the authors wanted a design that "does not depend on extra detection circuits"; Genêt et al.'s caching "is not fully applicable to stateless schemes" — [ALCZ20 §V.C](https://www.ost.ch/fileadmin/dateiliste/3_forschung_dienstleistung/institute/imes/publikationen/2020_fpga-based_sphincsplus_implementations_-_mind_the_glitch.pdf)

SLasH-DSA (Boy, Purnal, Pätschke, Wilke, Eisenbarth; arXiv 2509.13048, v. Feb 2026; to appear at uASC 2026):

- Software-only Rowhammer attack on OpenSSL 3.5.1 SLH-DSA on DDR4; universal forgery for SHAKE-128f (deterministic), SHA2-128s and SHAKE-192f (randomized) after one hour (deterministic) or eight hours (randomized) of hammering plus post-processing — [SLasH abstract, §1](https://arxiv.org/abs/2509.13048)
- Fault target is the `lnode` buffer in `xmss_node` during XMSS tree computation, exploiting "the extended lifetime of lnode on the stack"; larger XMSS trees give a larger time window, so "fast" variants are "less temporally suitable" — [SLasH §6](https://arxiv.org/abs/2509.13048)
- Threat model: DDR4, attacker co-located on the same core as the victim for page injection; the authors note Rubicon shows page injection across CPUs — [SLasH §3, §10](https://arxiv.org/abs/2509.13048)
- On Genêt's countermeasures: layer caching "shows varying degrees of effectiveness, depending on the number of cached layers"; branch caching "is ineffective in protecting SLH-DSA, as cache misses and therefore recomputations of WOTS+ instances are inevitable with reasonably sized caches" — [SLasH §9.1](https://arxiv.org/abs/2509.13048)
- "To summarize, the best current solution to protect the scheme is redundancy, where (parts of) the signature is verified by duplicate computation" — [SLasH §9.1](https://arxiv.org/abs/2509.13048)
- Disclosure: reported to OpenSSL on 4 Aug 2025, acknowledged 7 Aug 2025; "We were informed that fault attacks are outside of OpenSSL's threat model, and permission was granted to release our findings." — [SLasH §1.2](https://arxiv.org/abs/2509.13048)
- Caveat by the authors: "newer hardware incorporates novel Rowhammer defenses, and newer software versions may include additional countermeasures. Future work should investigate the attack's effectiveness on more recent and varying system configurations." — [SLasH §8.1](https://arxiv.org/abs/2509.13048)

Related, not in the requested list but relevant:

- PQShield talk (Prest with Thillard, Oct 2024), "Attacking and Protecting SLH-DSA against Fault Injections": discusses three countermeasures (caching, redundancy, redundancy + dummies/randomization); "Caching strategies are too costly"; "Best countermeasure yet: redundancy", stated as secure up to r−1 faults for r repetitions; with protected comparisons the attacker "must inject twice the same fault"; adds random execution order of independent operations (FORS leaves, hypertree levels, W-OTS+ chain steps) so that redundancy is "probably secure" against more than r−1 faults (slides, not peer-reviewed) — [Prest slides](https://tprest.github.io/pdf/slides/fault-ihp-2024.pdf)
- SLotH hardware accelerator (Saarinen, CRYPTO 2024 / NIST 5th PQC conference): "redundancy via error detection/correction and repeated computations appears to be the only robust countermeasures, assisted by control flow randomization against targeted faults"; "The relatively small size of SLotH allows one to instantiate two or more copies of it in hardware. To counter targeted faults and dual-fault attacks, each instance should be independently randomized, and special care must be taken when implementing cross-checks. We leave this for future work." — [SLotH](https://csrc.nist.gov/csrc/media/Events/2024/fifth-pqc-standardization-conference/documents/papers/accelerating-slh-dsa.pdf)
- "SHAFI" (2026), a countermeasure based on address masking claimed to make faulty signatures unanalysable in ChipWhisperer experiments (secondary: search-result summary of a project showcase page; not read, not peer-review-verified) — [SHAFI showcase](https://cyberinitiative.org/research/research-showcase/2026/shafi.html)
- Gavrilan et al., "Towards Fault Resilient SPHINCS+ Implementations" / Impeccable Keccak (TCHES 2024): 3.2x area, detects up to 3-bit errors (secondary: as described by Li26 and a search summary; paper not read) — [TCHES article 11424](https://tches.iacr.org/index.php/TCHES/article/download/11424/10930/11701)

### Inferences
- The literature's ranking is stable from 2018 to 2026: redundancy first, caching a distant partial measure, verify-after-sign a cheap extra, hedging not a defence.
- ALCZ20's 20% coverage result for duplicating only the hash core is the one empirical data point against "protect only the hash function" designs under global glitches, and it supports Genêt's remark that hash-only fault detection is insufficient.
- SLasH's "(parts of) the signature" wording leaves room for partial redundancy but the paper gives no design or measurement for it.

### Gaps
- No published measurement of software redundancy overhead for SLH-DSA beyond "factor 2" statements.
- I did not read Kermani et al. (RESN) directly; its content is reported via CMP18, GKPM18 and ALCZ20.

## 4. Why verify-after-sign is ineffective, where it still helps, and why OTS caching works for stateful schemes but not SPHINCS+

### Takeaway
A fault in an XMSS subtree changes both the root that the upper W-OTS+ signs and the authentication path in the signature in a consistent way, so the verifier recomputes the same wrong root and accepts. Verification only catches the minority of faults that corrupt a value on the signed leaf-to-root path or the message digest. Caching is complete in stateful schemes because the signer knows which few trees are live; a stateless signer visits pseudo-random paths across up to 2^63–2^68 leaves, so cache misses can be forced in 2^3–2^12 queries at the top layer.

### Cited Findings
- Mechanism: "Not only the root node but also one node in the authentication path (part of the SPHINCS+ signature) has an altered value. Because the change in the root node is a function of the changed node in the authentication path, the exact same change in the root node results when the verification algorithm is called. This leads to the behavior that the SPHINCS+ signature remains valid even if a fault has been injected." — [ALCZ20 §V.A](https://www.ost.ch/fileadmin/dateiliste/3_forschung_dienstleistung/institute/imes/publikationen/2020_fpga-based_sphincsplus_implementations_-_mind_the_glitch.pdf)
- Which faults verify: in a FORS tree, "A verifiable signature is obtained when a fault hits any value involved in an authentication path", whereas "A non-verifiable but correct signature is obtained when a fault hits any value on the path from a leaf to the root"; a fault in H_msg gives a "non-verifiable and incorrect" signature; a fault in the PRF_msg randomizer gives a valid signature and is not exploitable — [Gen23 §4.1](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Share still verifying after a random hash fault: 0.86–0.95 depending on parameter set (Table 4 values listed in section 1) — [Gen23 Table 4](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Experimental split (256s-robust, top layer, 10 trials of 512 queries): mean 92.7 faulty signatures of which 76.4 verifiable and 16.3 non-verifiable — [Gen23 Table 16](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- In Li26's 128f experiment, of about 175 faulty signatures per 1,024, about 166 had a faulty root (exploitable) and 8–12 were "Faulty Signature, Root Correct" — [Li26 Table 6](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- Non-verifiable faulty signatures are still dangerous if released: the attack works with "two non-verifiable faulty signatures of the same W-OTS+ keypair" — [Gen23 §1.1](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Where it helps: "Verification, on the other hand, is still recommended as non-verifiability (even though unlikely) implies the occurrence of a fault." — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- With RESN-style protection of tree hashing, the remaining fault (root computation) gives an invalid signature that verification catches — [CMP18 §3.4](https://eprint.iacr.org/2018/102)
- IETF guidance: "Verifying a signature before releasing the signature value is a typical fault-attack countermeasure; however, this countermeasure is not effective for SLH-DSA" — [RFC 9814 §Security Considerations](https://www.rfc-editor.org/rfc/rfc9814.txt); same text in [RFC 9909](https://www.rfc-editor.org/rfc/rfc9909.txt)
- Stateful schemes: NIST notes that in some HSS / XMSS^MT implementations "the root of the LMS or XMSS tree used to create the signature is signed by its parent each time a signature is generated", and that "such implementations are vulnerable to fault injection attacks. Implementations compliant with this publication must sign the root of each tree only once. The resulting signature may be stored within the cryptographic module, or it may be exported from the cryptographic module for storage elsewhere." — [NIST SP 800-208, §8.1 footnote](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-208.pdf)
- Why that works: "the subtrees involved in stateful schemes provide only a limited number of signatures whose availability is remembered by the signer. Thus, once computed, the signature of a subtree can be retained as long as the subtree is involved in new signatures, at which point it is replaced by the next subtree in line. This prevents faulty recomputations of the signatures by caching only one W-OTS+ per layer." — [Gen23 §5.2](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Why it fails statelessly: "as long as one-time signatures are being recomputed on the fly, the risk of reusing a one-time key pair to sign an unexpected message will always be present" — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Query cost to defeat caching: static layer cache with top layer cached, 256s: about 2^10 queries at fault probability about 1/3 (experiment). Dynamic branch cache: 2^8.6–2^12 expected queries to force a recomputation at N = 2^9, 2^7.7–2^10.8 at N = 2^8, 2^3.5–2^4.9 at N = 2^3; experiment at 2/3 coverage of a 256-leaf top layer: 318.6 queries, forgery from about 2^9 queries — [Gen23 Tables 12, 15, 17](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- One-fault-model cost with c top layers protected (SRCC or W-OTS+ cache): 2^27 (128s, 192s, c=2), 2^24 (256s, c=2), 2^21 (128f, 192f, c=6), 2^20 (256f, c=4) — [Li26 Table 7](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- A cache that returns stored signatures without checking the root signs faulty lower roots silently — [Li26 §4.2](https://tches.iacr.org/index.php/TCHES/article/view/13073)

### Inferences
- Verify-after-sign in SLH-DSA is a detector for "a fault happened", useful as a tripwire (alarm, key quarantine, rate limiting) but not as a gate that makes release safe.
- The verifiable fraction is higher for "s" parameter sets (0.91–0.95) than "f" sets (0.86–0.91), so verify-after-sign helps slightly more on "f" sets.
- A static cache of the full top layers on a server (tens of MB for c = 2 on "s" sets) is affordable and raises one-fault query cost by 2^18 or so, but the birthday attack among faulty signatures roughly halves the exponent.

### Gaps
- No source quantifies detection value of verify-after-sign specifically for memory faults in long-lived stack buffers (the SLasH target); Gen23's fractions are for uniformly random hash-output faults.

## 5. Redundancy design options and common-mode faults

### Takeaway
The papers agree on recompute-and-compare, recommend diversity (different implementations, hardware modules, placement, time offset, independent randomization) to avoid identical faults in both runs, and warn that the comparison itself must be protected. Specific guidance on persistent common-mode faults (a corrupted stored value read by both runs) is thin: only Jolt's "each copy stored in different memory locations" and Genêt's remark that device memory needs protection.

### Cited Findings
- Full duplicate signing: "recomputing a same signature multiple times (ideally, with different implementations) and abort the procedure in case a mismatch is detected. Even though parallelizable, this solution at least doubles the signing time" — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Cost: "a factor 2 in time and space" — [CMP18 §3.4](https://eprint.iacr.org/2018/102)
- Subtree-root granularity: "only a small part of the execution will be faulted and thus the redundancy must be checked for each of the roots of a Merkle sub-tree" — [CMP18 §3.4](https://eprint.iacr.org/2018/102)
- Attacker requirement under redundancy: "the fault should be exactly replicable on both executions" — [CMP18 §3.4](https://eprint.iacr.org/2018/102); "must inject twice the same fault" — [Prest slides](https://tprest.github.io/pdf/slides/fault-ihp-2024.pdf)
- r-fold redundancy is "Secure up to r-1 faults" assuming secure checks and sanitized inputs; adding random operation ordering makes it "Probably secure to > r-1 faults" — [Prest slides](https://tprest.github.io/pdf/slides/fault-ihp-2024.pdf)
- Diverse hardware: "These recomputations could be done by different hardware modules, so obtaining the same fault is unlikely"; majority voting is mentioned as an alternative to abort — [GKPM18 §4](https://eprint.iacr.org/2018/674)
- Simultaneous with spatial diversity and a time offset: two identical cores "placed and routed in different regions"; a global glitch "will most probably affect both cores, but it is highly unlikely that exactly the same bit-flip will occur. By delaying one of the cores by a few clock cycles, it is even more difficult" — [ALCZ20 §V.C](https://www.ost.ch/fileadmin/dateiliste/3_forschung_dienstleistung/institute/imes/publikationen/2020_fpga-based_sphincsplus_implementations_-_mind_the_glitch.pdf)
- Partial duplication is not enough under global faults: hash core only gives 20% coverage; RAM or control unit duplication adds nothing notable — [ALCZ20 §V.C](https://www.ost.ch/fileadmin/dateiliste/3_forschung_dienstleistung/institute/imes/publikationen/2020_fpga-based_sphincsplus_implementations_-_mind_the_glitch.pdf)
- Sequential recomputation with a different processing order (RESN) increases signing time — [ALCZ20 §V.C](https://www.ost.ch/fileadmin/dateiliste/3_forschung_dienstleistung/institute/imes/publikationen/2020_fpga-based_sphincsplus_implementations_-_mind_the_glitch.pdf)
- Dual-fault attacks and cross-checks: "To counter targeted faults and dual-fault attacks, each instance should be independently randomized, and special care must be taken when implementing cross-checks." — [SLotH](https://csrc.nist.gov/csrc/media/Events/2024/fifth-pqc-standardization-conference/documents/papers/accelerating-slh-dsa.pdf)
- Rowhammer-specific redundancy advice (written for ECDSA/RSA): "sign multiple times with the same values (with each copy stored in different memory locations) and then check if the results match. The adversary would have to inject the same fault multiple times into the same positions in all signing operations to succeed. In addition to the overhead, as before the check step might become a target to instruction skipping attacks." — [Jolt §9.2](https://eprint.iacr.org/2022/1669)
- Check-skipping risk applies to verify-after-sign too: "there is a chance of the checking mechanism itself becoming a victim of the attack by using instruction skips via opcode flipping" — [Jolt §9.2](https://eprint.iacr.org/2022/1669)
- Memory needs protection as well as computation: hardware-level protection "would require fault-protection mechanisms not only in the hash function implementation, but also in the other subroutines of the scheme, as well as in the device memory" — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- IETF: "Redundancy by replicating the signature-generation process MAY be used as an effective fault-attack countermeasure for SLH-DSA [Ge2023]; however, the SLH-DSA signature generation is already considered slow." — [RFC 9814](https://www.rfc-editor.org/rfc/rfc9814.txt)
- Root comparison against a stored reference (SRCC) is a redundancy variant that trades recomputation for storage and detects faults before the upper W-OTS+ signs — [Li26 §4.2](https://tches.iacr.org/index.php/TCHES/article/view/13073)

### Inferences
- Compare-before-release is implied by every source ("abort the procedure in case a mismatch is detected"); none discusses comparing after release. For SLH-DSA the comparison must gate the output because even one released faulty signature can be enough.
- The intermediate design the literature points to but does not measure: recompute each XMSS root (or the whole XMSS layer) twice and compare before invoking the upper W-OTS+ signature. This matches CMP18's per-root requirement and catches the fault before key reuse instead of after. Its cost is still about 2x, because tree hashing dominates signing.
- A cheaper asymmetric variant is to protect the top c layers with stored roots (SRCC) and apply recompute-and-compare below; no paper evaluates this combination.
- Common-mode cases not addressed by simple re-execution: (a) corrupted long-lived inputs shared by both runs (SK.seed, PK.seed, the message digest, the tree index); (b) deterministic transient faults at the same instruction in both runs; (c) corrupted code. For (a), a corrupted SK.seed or PK.seed changes every derived value consistently, yielding a signature that fails verification against the true public key, so verify-after-sign complements redundancy here. A corrupted index or address used identically in both runs is the dangerous case, since it can make a W-OTS+ key sign a different root in both runs with the results matching. This reasoning is mine, not from a cited paper.
- In a Rowhammer setting, a flipped bit in a stack buffer such as `lnode` persists until overwritten, so a second run that reuses the same physical page at the same offset shortly after could see a different fault pattern only by timing; using separate memory (different pages or frames) for the second computation, per Jolt's advice, is the relevant diversity.

### Gaps
- No paper found that formally analyses common-mode or persistent faults for redundant SLH-DSA, nor that compares time-separated versus simultaneous recomputation quantitatively. The Prest/Thillard slides are the closest to a formal model and are not a published paper as far as I could find.
- No published benchmark of root-only or layer-only redundancy overhead.

## 6. Does hedged (randomized) signing help, and what do FIPS 205 and the SPHINCS+ specification say?

### Takeaway
Hedging raises the number of signatures an attacker must collect, because the same message no longer revisits the same low-layer W-OTS+ instances, but top-layer instances are few and still collide quickly. FIPS 205 motivates hedging by side channels, not faults; the SPHINCS+ specification calls it "one additional line of defense", which Genêt explicitly rejects as unreliable.

### Cited Findings
- FIPS 205 §9.2: "The hedged variant is the default and should be used on platforms where side-channel attacks are a concern." `addrnd` "shall be an n-byte random value"; the deterministic variant "is available for platforms where a random bit generator is not available" — [FIPS 205 §9.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf)
- FIPS 205 §3.2: "Care must be taken to protect implementations against attacks, such as side-channel attacks or fault attacks [17, 18, 19, 20, 21]" (the references include CMP18, GKPM18 and Gen23). It prescribes no specific fault countermeasure — [FIPS 205 §3.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf)
- SPHINCS+ specification (round 3.1) §9.4: "We expect that any implementation of SPHINCS+ without dedicated protection against differential power or electromagnetic radiation (EM) attacks or against fault-injection attacks will be vulnerable to such attacks. Deployment scenarios of SPHINCS+ in which an attacker is assumed to have the power to mount such attacks require specially protected implementations. … for protection against fault-injection attacks countermeasures on the hardware level. One additional line of defense against such advanced implementation attacks is included in the specification of SPHINCS+, namely the option to randomize the signing procedure via the value OptRand" — [SPHINCS+ r3.1 spec §9.4](https://sphincs.org/data/sphincs+-r3.1-specification.pdf)
- The specification says the secret key carries a copy of the public key because `spx_sign` needs PK.seed "and possibly … PK.root for fault attack mitigation" (i.e. to allow verification after signing) — [SPHINCS+ r3.1 spec §6](https://sphincs.org/data/sphincs+-r3.1-specification.pdf)
- Genêt's reading of the specification: it presents "two mechanisms that address fault attacks: randomizing the signing procedure, and including the public key in the signing procedure so the resulting signatures can be verified"; both are found insufficient — [Gen23 §1.1](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- "randomized signing may be disabled as such measure is not a reliable way to prevent the fault attack" (unless the adversary can query any message) — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Compared with ML-DSA: verification or randomization are effective against differential fault attacks on Dilithium, but "both of these approaches have been shown to be ineffective when applied to SPHINCS+"; SPHINCS+ "is vulnerable even when the device signs different and uncontrolled messages" — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Quantified effect in practice: SLasH needed one hour of hammering for deterministic signing versus eight hours for randomized signing, and reports randomization "significantly complicates the attack methodology"; successful forgeries include randomized SHA2-128s and SHAKE-192f. Some randomized parameter sets were not broken either for lack of faulted signatures (SHAKE-128s) or because grafting cost was too high (2^85.85 hashes for SHAKE-128f randomized) — [SLasH §1, §7, §8](https://arxiv.org/abs/2509.13048)
- Hypertree effect: with randomized signing "the address of FORS will differ, making it harder for the attacker to find a WOTS+ to be reused. Due to the hypertree structure, the likelihood of WOTS+ reuse increases at higher layers." — [Li26 §2.2](https://tches.iacr.org/index.php/TCHES/article/view/13073)
- Top-layer collision cost under hedging: 2^3 (128f, 192f), 2^4 (256f), 2^8 (192s, 256s), 2^9 (128s) signatures on average — [Gen23 Table 5](https://tches.iacr.org/index.php/TCHES/article/view/10278); [Li26 Table 7](https://tches.iacr.org/index.php/TCHES/article/view/13073)

### Inferences
- Hedging helps by roughly an order of magnitude in attack time in the one end-to-end demonstration (1 h vs 8 h), and it removes the cheapest attack (same message signed twice, one faulted). It should be kept on, but not counted as a fault countermeasure.
- Genêt's "may be disabled" remark is about fault resistance only; FIPS 205's side-channel rationale for hedging still stands.
- "f" parameter sets have tiny top trees (2^3 or 2^4 leaves), so hedging buys the least there.

### Gaps
- No source quantifies hedging benefit beyond the SLasH timing and Gen23's query counts.

## 7. System-level mitigations for server deployments (Rowhammer class)

### Takeaway
The Rowhammer literature treats every platform mitigation as partial: DDR4 TRR is bypassed, ECC raises cost but has been bypassed and adds timing channels, DDR5 with TRR and on-die ECC was broken by Phoenix in 2025, guard rows are bypassed by non-adjacent patterns, and PRAC is not widely deployed. SLasH's authors conclude that PQC implementations need hardening themselves; software advice from Jolt is verify-after-sign plus redundant signing with separate memory, neither of which fully suits SLH-DSA.

### Cited Findings
- TRR (DDR4): "TRR is ineffective against advanced hammering patterns"; SLasH's own attack "bypasses the Target Row Refresh (TRR) mitigation" on its DDR4 targets — [SLasH §1, §9.4](https://arxiv.org/abs/2509.13048)
- ECC: "Hardware-supported Error-Correcting Codes (ECC) can detect and correct bit flips, but increases DRAM cost and may be ineffective against certain Rowhammer attacks or introduce new attack vectors such as timing-based attack" (citing ECCploit and ECC.fail among others) — [SLasH §9.4](https://arxiv.org/abs/2509.13048)
- DDR5: "Even DDR5, while introducing new countermeasures, has been found to be susceptible to Rowhammer attacks" — [SLasH §9.4](https://arxiv.org/abs/2509.13048)
- Guard rows: "OS-level mitigations like guard rows around sensitive memory pages prevent some Rowhammer attacks but introduce high memory and performance costs. They can furthermore be bypassed by attacks using non-adjacent aggressor rows" (Half-Double-style) — [SLasH §9.4](https://arxiv.org/abs/2509.13048)
- Overall: "all of these countermeasures have individual limitations, are not universally applicable, or are not effective against all Rowhammer attacks" — [SLasH §9.4](https://arxiv.org/abs/2509.13048)
- SLasH abstract-level conclusion (abstract summary): PQC implementations need additional hardening or hardware defences against Rowhammer — [SLasH abstract](https://arxiv.org/abs/2509.13048)
- Phoenix (ETH Zurich COMSEC with Google, IEEE S&P 2026): triggers bit flips on all 15 SK Hynix DDR5 UDIMMs in the test pool, with the first Rowhammer privilege-escalation exploit on DDR5; raising the refresh rate 3x stopped it on tested devices at 8.4% SPEC2017 overhead; on-die ECC does not stop it because flips accumulate between corrections — [Phoenix paper](https://comsec-files.ethz.ch/papers/phoenix_sp26.pdf)
- PRAC (per-row activation counting, DDR5 JEDEC feature) is the principled fix the Phoenix authors point to, but current systems generally lack support (secondary: search summary of Google's post) — [Google Security Blog, Sept 2025](https://security.googleblog.com/2025/09/supporting-rowhammer-research-to.html)
- PRAC's security depends on vendor implementation choices and it can open timing channels (abstract/summary only) — [arXiv 2505.10111](https://arxiv.org/pdf/2505.10111)
- Jolt (Mus et al., IEEE S&P 2023; Rowhammer on TLS signing in OpenSSL, LibreSSL, wolfSSL, s2n, SymCrypt): "ECC countermeasure is not secure either"; TRR "has also been bypassed"; software countermeasures proposed are verify-after-sign ("approximately three times faster than the double signing procedure … trivial to implement"), redundant signing with copies "stored in different memory locations", and masking of sensitive values; both checks can be skipped by opcode-flip instruction skips — [Jolt §2, §9.2](https://eprint.iacr.org/2022/1669)
- Jolt's findings on deployed checks: "The problem is exacerbated by missing (or insufficient) signature checks and worse incorrect handling of detected faults. For instance, in Microsoft Symcrypt only the first signature is checked"; "despite extensive fault checks implemented in OpenSSL, RSA signatures are still vulnerable" — [Jolt §1, §11](https://eprint.iacr.org/2022/1669)
- Other Rowhammer-on-PQC results named by SLasH: PQHammer (key recovery on BIKE, Kyber/ML-KEM and Dilithium/ML-DSA) and Crowhammer (Falcon key recovery); "This line of research highlights the need to include Rowhammer attacks against post-quantum cryptography in the threat models." — [SLasH §9.2](https://arxiv.org/abs/2509.13048)
- Co-location requirement: SLasH assumes attacker code on the same machine, core co-located for page injection; Rubicon extends page injection across CPUs — [SLasH §3, §10](https://arxiv.org/abs/2509.13048)
- Data lifetime matters: SLasH targets `lnode` because it "remains on the stack for a significant portion [of the] algorithm's runtime"; shorter-lived values at lower tree levels are harder to hit, and the attack used performance degradation of the victim to widen the window — [SLasH §6](https://arxiv.org/abs/2509.13048)

### Inferences
- Measures that plausibly reduce exposure, ranked by how directly the sources support them: (1) do not share physical memory with untrusted tenants (the SLasH threat model requires co-location); (2) algorithm-level redundancy; (3) ECC plus DDR5 with current mitigations as cost-raisers, not guarantees; (4) minimise the lifetime of intermediate nodes in DRAM. Item (4) follows from SLasH's target analysis but is my inference; SLasH does not list it as a countermeasure, and stack contents still live in DRAM.
- Memory integrity (as opposed to encryption) would turn a flipped bit into a detected error rather than a silently wrong value. Memory encryption without integrity turns a single-bit flip into a pseudo-random block corruption, which is still an exploitable fault for SLH-DSA because any wrong node value works. This is general reasoning; I found no source evaluating SGX/TDX/SEV against SLH-DSA faults.
- An HSM or dedicated signer removes the co-located-attacker Rowhammer vector but reintroduces the physical fault-injection threat model that the original papers studied, and natural bit errors still apply (Gen23's DRAM error-rate argument).

### Gaps
- No primary source read for ECCploit, ECC.fail, TRRespass, Half-Double or ZenHammer in this pass; they are reported only through SLasH's and Jolt's related-work descriptions and search summaries.
- Nothing found on SGX/TDX/SEV memory encryption or integrity as a defence for SLH-DSA specifically, nor on FrodoKEM Rowhammer countermeasure recommendations (only a title, "When Frodo Flips", surfaced in a bibliography).
- No data on SLasH-style attacks against DDR5, ECC server DIMMs, or libraries other than OpenSSL 3.5.1.
- I did not read the PQHammer or Crowhammer papers; their countermeasure sections are not covered.

## 8. Standards, certification regimes and vendors

### Takeaway
No standard requires an SLH-DSA fault countermeasure. FIPS 205 only says "care must be taken"; the CMVP guidance requires known-answer self-tests and a deliberately weakened pairwise consistency test; the IETF RFCs say verify-after-sign is ineffective and redundancy "MAY" be used; SP 800-208 is the one place NIST mandates a fault-motivated rule, and it applies to stateful schemes only. I found no library that implements redundancy or caching, and OpenSSL has stated fault attacks are outside its threat model.

### Cited Findings

NIST and CMVP:

- FIPS 205 §3.2 warns about fault attacks and cites the grafting literature but specifies no countermeasure — [FIPS 205](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf)
- SP 800-208: implementations "must sign the root of each tree only once" (stateful LMS/HSS, XMSS/XMSS^MT) — [NIST SP 800-208](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-208.pdf)
- FIPS 140-3 IG 10.3.A requires SLH-DSA cryptographic algorithm self-tests (CASTs) for signature generation, verification and key generation as known-answer tests; it is "sufficient that the CASTs exercise the smallest parameter set (lowest height trees) supported by the module" — [FIPS 140-3 IG, fetched 2026-12-04](https://csrc.nist.gov/csrc/media/Projects/cryptographic-module-validation-program/documents/fips%20140-3/FIPS%20140-3%20IG.pdf)
- Pairwise consistency test: "For key pairs generated for use with approved algorithms in SP 800-208 and FIPS 205, the PCT … may be limited to confirming the same key identifier (I in the case of LMS, SEED in the case of XMSS and PK.SEED for SLH-DSA) is shared by the resulting public and private key following generation" — [FIPS 140-3 IG 10.3.A Additional Comment](https://csrc.nist.gov/csrc/media/Projects/cryptographic-module-validation-program/documents/fips%20140-3/FIPS%20140-3%20IG.pdf)
- The IG recognises a "fault-detection test" as one permitted form of algorithm self-test ("fault detection mechanisms integrated within the cryptographic algorithm implementation") but a text search of the IG shows no SLH-DSA-specific fault requirement; other "fault induction" mentions are in the physical-security tables — [FIPS 140-3 IG](https://csrc.nist.gov/csrc/media/Projects/cryptographic-module-validation-program/documents/fips%20140-3/FIPS%20140-3%20IG.pdf)
- BoringSSL's SLH-DSA source carries a comment quoting the reduced PCT allowance, and wolfSSL's implements a PCT that compares the regenerated public key — source files [BoringSSL slhdsa.cc.inc](https://github.com/google/boringssl/blob/main/crypto/fipsmodule/slhdsa/slhdsa.cc.inc), [wolfSSL wc_slhdsa.c](https://github.com/wolfSSL/wolfssl/blob/master/wolfcrypt/src/wc_slhdsa.c)

IETF:

- RFC 9814 (SLH-DSA in CMS): "Implementers should consider their particular use cases and may choose to implement optional fault-attack countermeasures [CMP2018] [Ge2023]. Verifying a signature before releasing the signature value is a typical fault-attack countermeasure; however, this countermeasure is not effective for SLH-DSA [Ge2023]. Redundancy by replicating the signature-generation process MAY be used as an effective fault-attack countermeasure for SLH-DSA [Ge2023]; however, the SLH-DSA signature generation is already considered slow." — [RFC 9814](https://www.rfc-editor.org/rfc/rfc9814.txt)
- RFC 9909 (SLH-DSA in X.509): "Fault attacks can lead to forgeries of message signatures … Redundancy by replicating the signature generation process can be used as an effective fault attack countermeasure for SLH-DSA" — [RFC 9909](https://www.rfc-editor.org/rfc/rfc9909.txt)

Libraries (source inspection on 2026-12-04 of default-branch files; keyword search for fault, redundan, glitch, rowhammer, recompute):

- OpenSSL: no fault countermeasure in `crypto/slh_dsa/slh_dsa.c`, `slh_xmss.c`, `slh_dsa_key.c` (a pairwise key check exists). OpenSSL's security policy lists "physical fault injection", "CPU/hardware flaws" and "same physical system side channel" as outside its threat model — [OpenSSL security policy](https://github.com/openssl/general-policies/blob/master/policies/security-policy.md); [slh_dsa.c](https://github.com/openssl/openssl/blob/master/crypto/slh_dsa/slh_dsa.c)
- OpenSSL told the SLasH authors that "fault attacks are outside of OpenSSL's threat model" — [SLasH §1.2](https://arxiv.org/abs/2509.13048)
- BoringSSL: no matches in `slhdsa.cc.inc` or `merkle.cc.inc` — [BoringSSL slhdsa](https://github.com/google/boringssl/blob/main/crypto/fipsmodule/slhdsa/slhdsa.cc.inc)
- wolfSSL: no matches in `wc_slhdsa.c` other than the keygen PCT — [wolfSSL wc_slhdsa.c](https://github.com/wolfSSL/wolfssl/blob/master/wolfcrypt/src/wc_slhdsa.c)
- Botan: no matches in `sphincsplus.cpp`; the only related comment restates FIPS 205's hedged-default text — [Botan sphincsplus.cpp](https://github.com/randombit/botan/blob/master/src/lib/pubkey/sphincsplus/sphincsplus_common/sphincsplus.cpp)

HSMs and hardware:

- Entrust nShield firmware v13.8.0 is described as the only HSM with CAVP-validated native SLH-DSA; Utimaco lists it as roadmap; Thales not confirmed in shipping firmware (secondary: search summary of an MDPI paper and a vendor-comparison blog; unverified and possibly dated) — [MDPI Electronics 15(15):3250](https://www.mdpi.com/2079-9292/15/15/3250)
- Hardware IP designers treat redundancy as required for root-of-trust use: "Since such attacks are highly relevant for the RoT applications where SLotH is intended, redundancy is required", left as future work — [SLotH](https://csrc.nist.gov/csrc/media/Events/2024/fifth-pqc-standardization-conference/documents/papers/accelerating-slh-dsa.pdf)
- PQShield (commercial PQC IP vendor) has publicly presented redundancy with randomized ordering as "best countermeasure yet" for SLH-DSA — [Prest slides](https://tprest.github.io/pdf/slides/fault-ihp-2024.pdf)

### Inferences
- A FIPS 140-3 validated SLH-DSA module can be fully compliant with zero protection against the grafting attack; the self-tests run at power-up or first use and do not observe per-signature faults.
- The reduced PCT for hash-based schemes means even key-generation faults (a wrong PK.root) are not necessarily caught by the mandated test.
- As of December 2026 the grafting attack is treated by mainstream software libraries as out of scope, while standards text pushes the decision to deployers.

### Gaps
- Not checked in source: AWS-LC's SLH-DSA core (I fetched only a generic wrapper file), Bouncy Castle (fetch failed), liboqs, pqm4, Go and Rust libraries. The keyword search is a quick screen, not an audit; an unlabelled double-compute would not be found by it.
- No public statement found from Thales, Utimaco, Entrust, AWS, Google or Cloudflare about fault countermeasures in their SLH-DSA implementations. Vendor security policies for validated modules were not retrieved.
- BSI (TR-02102, AIS 46) and ANSSI guidance on fault resistance of hash-based signatures: nothing primary retrieved. A search returned only secondary blogs saying BSI and ANSSI recommend SLH-DSA; I could not confirm any fault-specific requirement. Common Criteria evaluations at high attack potential generally include fault injection for smartcard-class products, but I have no source tying that to SLH-DSA.
- I did not verify whether FIPS 140-3 Level 3/4 physical-security requirements (EFP/EFT, fault induction) have been interpreted for SLH-DSA.

## 9. Precedent: the RSA-CRT (Bellcore) fault attack and why it does not transfer

### Takeaway
RSA-CRT was fixed cheaply because a faulty RSA signature is always invalid, so one public-key verification before release detects every exploitable fault. In SLH-DSA most exploitable faulty signatures are valid, the secret leaks through an internal one-time signature rather than through the final output's validity, and there is no cheap independent check, so the equivalent protection costs a second signing.

### Cited Findings
- Boneh, DeMillo and Lipton showed that "a faulty RSA signature along with its message enables the recovery of the signing key" — [Gen23 §1](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- "The obvious countermeasure is to verify the correctness of the signature y by checking y^e ≡ x (mod n)", without CRT — [Weimer, "Factoring RSA Keys With TLS Perfect Forward Secrecy", Red Hat, Sept 2015, §1.3](https://people.redhat.com/~fweimer/rsa-crt-leaks.pdf)
- OpenSSL "performs a verification and re-computes the signature without the CRT optimization if a fault has been detected"; Weimer notes residual concern because repeated faults in the fallback could "conceivably still reveal the key over time, but several thousand faulty signatures are needed" — [Weimer §1.3.1](https://people.redhat.com/~fweimer/rsa-crt-leaks.pdf)
- GnuPG and OpenSSL "introduced hardening against Lenstra's RSA-CRT attack"; NSS "simply reports an error to the caller if a signature fails to verify immediately after its computation"; Cryptlib supports the check but had it disabled by default; RSA blinding "does not stop" the leak — [Weimer §1.2–1.4](https://people.redhat.com/~fweimer/rsa-crt-leaks.pdf)
- Weimer's study is the evidence that such faults happen in the field: it factored RSA keys by observing faulty signatures from real TLS servers — [Weimer abstract](https://people.redhat.com/~fweimer/rsa-crt-leaks.pdf)
- Verify-after-sign is cheap relative to re-signing for classical schemes: "approximately three times faster than the double signing procedure" — [Jolt §9.2](https://eprint.iacr.org/2022/1669)
- Even for RSA/ECDSA the check is not uniformly deployed or correct: ECDSA in five libraries was vulnerable, with "missing (or insufficient) signature checks and worse incorrect handling of detected faults" — [Jolt §11](https://eprint.iacr.org/2022/1669)
- Why it does not transfer: "a simple verification of the signature would not be efficient in our case as the attack provides valid signatures" — [CMP18 §3.4](https://eprint.iacr.org/2018/102)
- "the resulting faulty signature cannot be detected with the verification procedure" — [Gen23 abstract](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Lattice comparison: verification or randomization work against differential fault attacks on Dilithium, but "both of these approaches have been shown to be ineffective when applied to SPHINCS+" — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- The property that would restore the precedent: a design in which "a fault in the computation of the tree would result in a non valid signature … A simple check of the validity before returning the signature would prevent any fault attack", which CMP18 judged to need recomputing the whole hypertree per signature — [CMP18 §3.4](https://eprint.iacr.org/2018/102); Genêt lists "make faulty signatures always non-verifiable" as open future work — [Gen23 §7](https://tches.iacr.org/index.php/TCHES/article/view/10278)
- Standards reflect the difference: verify-before-release "is not effective for SLH-DSA" — [RFC 9814](https://www.rfc-editor.org/rfc/rfc9814.txt)

### Inferences
- Three structural differences explain the non-transfer: (1) validity: RSA-CRT faults always break the signature equation, SLH-DSA faults usually do not; (2) what leaks: RSA leaks a factor via one bad output, SLH-DSA leaks W-OTS+ chain values via two outputs that are each individually well-formed; (3) cost asymmetry: RSA verification is far cheaper than signing, while SLH-DSA has no cheap check that covers the fault, so protection costs about one more signing.
- The RSA precedent does transfer in one respect: OpenSSL-style "detect, then fall back or abort" handling, and Jolt's warning about incorrect failure handling, apply directly to how an SLH-DSA redundancy mismatch should be treated (abort and do not release either result).
- Another transferable lesson is that the RSA hardening was adopted only after field evidence (Weimer 2015) despite the attack being known since 1996–1997; SLH-DSA is at the "demonstrated end-to-end in software" stage (SLasH, 2025–2026) without library uptake.

### Gaps
- I did not retrieve OpenSSL's own documentation or commit history for the RSA-CRT check; the description is from Weimer's 2015 report and Jolt.
- No source found that states an SLH-DSA analogue of the RSA-CRT check has been adopted by any production library.
