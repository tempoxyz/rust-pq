# Published fault attacks on SPHINCS / SPHINCS+ / SLH-DSA signing (state as of December 2026)

Reading notes on provenance: full texts were read for CMP18 (author copy), GKPM18, Genêt 2023, Amiet et al. 2020, SLasH-DSA v2 (Feb 2026), Ahamed et al. ICCAD 2025, Wagner et al. 2023, Azouaoui et al. 2026/759 (partially), SPHINCS+ r3.1 spec, FIPS 205, SP 800-208. Items marked **[abstract/secondary only]** were not read in full. Exponents are written `2^x`. Layer-index conventions differ by paper and are stated where used.

Common mechanism in every paper below ("grafting tree" attack): the signer recomputes each XMSS subtree root on the fly and re-signs it with the same WOTS+ key of the layer above. A fault anywhere in the computation of a non-top subtree changes that root, so the parent WOTS+ key signs a second, different value. Two or more WOTS+ signatures under one key expose lower chain values; the attacker then searches offline for an attacker-generated subtree ("graft") whose root is signable with the exposed values, and can sign any message whose hypertree path passes through the compromised WOTS+ leaf.

---

## 1. Castelnovi, Martinelli, Prest — "Grafting Trees: a Fault Attack against the SPHINCS framework" (PQCrypto 2018, ePrint 2018/102)

### Takeaway
First fault attack on the SPHINCS framework: one correct plus one faulted signature of the same message (deterministic signing) gives universal forgery at about 2^34 offline hashes per message (256-bit hash, w=16); 3 faulted signatures cut this to about 2^20, and about 75 faulted signatures recover a whole WOTS key. The faulted signature still verifies, and the authors found no scheme-specific countermeasure, only generic redundancy.

### Cited Findings
- Two-step attack. Faulting step: "Two signatures for the same message are queried. During the second signature computation, a fault is provoked so that an OTS inside the sphincs framework ends up signing a different value than the first time." Grafting step: the two signatures are used "to recover parts of the secret key of the OTS which was subjected to the fault", and the attacker "generates a tree which is entirely under its control, and will use the compromised OTS to graft it to the sphincs tree". — [ePrint 2018/102](https://eprint.iacr.org/2018/102)
- What is faulted: the attacker "will perturb the operations done in the computation of the authentication path A(f_{d−2})", producing a Merkle root δ* ≠ δ that the top-layer WOTS key then signs. The paper's description targets a leaf of the top layer signing the root of the penultimate-layer tree. — [ePrint 2018/102](https://eprint.iacr.org/2018/102)
- Fault model (authors call it "a very weak one"): "only a single fault is needed per signature"; "the fault is very permissive as we do not use the actual value of the faulted variable: we need the variable to change but do not need to know the actual value of the change"; "the fault can be done in a wide time period". Constraint: "one can fault any node 'below' the authentication path, whereas it is not of interest for our purposes to fault any node 'above'." — [ePrint 2018/102](https://eprint.iacr.org/2018/102)
- Size of the target window: "in o-sphincs 33 227 hash computations may eventually be the target of the fault while 273 352 hash computations are available as targets in gravity-sphincs ... roughly 6% of the whole o-sphincs computation and 18% of the whole gravity-sphincs". Footnote: if the Gravity-SPHINCS top layer is not cached "this percentage falls drastically". — [ePrint 2018/102](https://eprint.iacr.org/2018/102)
- Faulted signature verifies (Remark 2): "The faulted overall sphincs signatures produced by this attack are valid. Indeed, σ*_{d−1} is the valid signature of δ*, computed from A(f_{d−2})*, which is given in the overall signature σ*. ... Thus σ* is accepted by the verification algorithm." — [ePrint 2018/102](https://eprint.iacr.org/2018/102)
- WOTS forgery probability with two signed values (from Groot Bruinderink–Hülsing): "she is able to forge a wots signature with a probability p_w ≈ 2^−34". — [ePrint 2018/102](https://eprint.iacr.org/2018/102)
- Index-seeking probability p_f (seed/randomizer search so the FTS index falls under the compromised WOTS leaf): "1 for o-sphincs, 2^−20 for gravity-sphincs, and 2^−3 (resp. 2^−8) for sphincs+-128f (resp. -128s)". — [ePrint 2018/102](https://eprint.iacr.org/2018/102)
- Forgery cost optimisations: the tree search and index search decouple, so trials drop "from 1/(p_f p_w) to 1/p_f + 1/p_w"; and because only a leaf plus authentication path must be produced (random path values, vary the last one), "each new trial now costs one hash instead of 2^15 hashes". Net: "from up to 2^15/(p_f p_w) hashes down to 1/p_f + 1/p_w hashes ... a drop from 2^69 to 2^34 for gravity-sphincs." — [ePrint 2018/102](https://eprint.iacr.org/2018/102)
- Trade-off table (Table 2, w=16, ℓ=67; attacker also holds the legitimate signature) — number of grafted trees to try vs. faulted signatures: 1 → 2^34.9; 2 → 2^24.0; 3 → 2^18.0; 4 → 2^14.2; 5 → 2^11.7; 10 → 2^5.5; 20 → 2^2.0. — [ePrint 2018/102](https://eprint.iacr.org/2018/102)
- Full WOTS key recovery: "One whole wots private key can thus be recovered querying 74.5 faulted signatures on average"; the last checksum chain start s_67 is needed only with probability 2^−30.7 and is ignored. — [ePrint 2018/102](https://eprint.iacr.org/2018/102)
- Headline numbers (conclusion): "After an initial cost of a single faulted message, it allows to forge signatures for any message at an (offline) cost of 2^34 hashes per message"; "we can forge any message at a cost of about 2^20 hashes functions knowing only 3 faulted messages." — [ePrint 2018/102](https://eprint.iacr.org/2018/102)
- Parameter sets considered (Table 1, all 128-bit quantum security, w=16, ℓ=67): o-sphincs (h=60, d=12), gravity-sphincs (h=60, d=6), sphincs+-128f (h=60, d=20), sphincs+-128s (h=64, d=8) — these are round-1 SPHINCS+ parameters, not FIPS 205 ones. "this document will only focus on the parameter sets targeting NIST's security level 1." — [ePrint 2018/102](https://eprint.iacr.org/2018/102)
- Countermeasures assessed:
  - Verify-after-sign: "a simple verification of the signature would not be efficient in our case as the attack provides valid signatures."
  - Redundancy: "may incur a significant overhead (for redundancy, a factor 2 in time and space)"; "the redundancy must be checked for each of the roots of a Merkle sub-tree"; it is "an efficient way to significantly constrain the attacker to a more powerful model as the fault should be exactly replicable on both executions."
  - Recomputing with Swapped Nodes (RESN, Mozaffari-Kermani et al.): "does not cover the Goldreich construction"; it "limits the fault to targeting only the computation of the root of the Merkle tree"; "in this case, the faulted signature will not be a valid one anymore".
  - Deriving the FTS index from public values only: rejected — "the cure would be worse than the disease", since an attacker could find k messages hitting one index with effort about k × 2^64, giving "universal forgeability of the targeted schemes without any fault."
  - Linking hypertree layers so a fault yields a root different from the public key: would work with a validity check, but "the whole hyper-tree would have to be recomputed for each signature, ensuing a huge overhead in signing time."
  - Conclusion: "While our attack can be thwarted by generic (but possibly costly) countermeasures against fault attacks, we did not find any specific countermeasure." — [ePrint 2018/102](https://eprint.iacr.org/2018/102)
- On determinism: "the deterministic nature of several hash-based signatures and their internal use of OTS can be a weakness against fault attacks." — [ePrint 2018/102](https://eprint.iacr.org/2018/102)

### Inferences
- The 2^34 figure is specific to n=256 bits (ℓ=67). For the n=128 and n=192 SLH-DSA sets the two-signature work factor is much lower (see section 7).
- The paper's "1 hash per trial" trick (random authentication path, vary the last node) applies because verifiers cannot check that a subtree was generated from a seed; later papers (Genêt 2023, SLasH-DSA) instead cost each trial as a full XMSS tree generation, which is why their hash counts are higher for the same success probability.

### Gaps
- No experiment; no treatment of randomized (hedged) signing beyond noting the index-seeking cost; no analysis of FIPS 205 parameter sets.

---

## 2. Genêt, Kannwischer, Pelletier, McLauchlan — "Practical Fault Injection Attacks on SPHINCS" (ePrint 2018/674)

### Takeaway
First practical demonstration: a single blind-ish voltage glitch on an Arduino Due (Cortex-M3) running SPHINCS-256 gave exploitable faulty signatures; 85 distinct faulty signatures recovered every attacked W-OTS+ secret value and the graft succeeded on the first trial, with q=5 the smallest set that produced a forgery. Caching one OTS per layer fully stops the attack for stateful schemes (XMSS^MT, HSS/LMS) but not for stateless ones.

### Cited Findings
- Abstract: "we mount the first practical fault attack against hash-based cryptography ... on an Arduino Due board featuring an ARM Cortex-M3 microprocessor running the original stateless scheme SPHINCS ... mountable with a simple voltage glitch injection on the targeted platform, which allowed us to collect enough faulty signatures to create a universal forgery within seconds." — [ePrint 2018/674](https://eprint.iacr.org/2018/674)

### Gaps
- NOTE: these notes are INCOMPLETE. Writing stopped partway through section 2. Section 1 (ePrint 2018/102) is complete; section 2 has only its takeaway and first finding. Nothing was written for the other key questions.
