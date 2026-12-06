# Likelihood of computation and memory faults on modern server hardware (accidental and attacker-induced), as of December 2026

Scope note: research conducted 2026-12-04. Papers marked "(read in full text)" were downloaded and text-extracted; the rest are from publisher pages or search-result summaries and are flagged where only a secondary summary was seen. All calculations under "Inferences" are this researcher's extrapolations, not published figures.

## 1. DRAM error rates in the field (with and without ECC); how often does a flip escape ECC silently?

### Takeaway
Raw DRAM errors are common at fleet scale (around 8% of DIMMs see a correctable error per year in the classic Google study) but are dominated by hard, recurring faults concentrated in a few DIMMs. Silent escapes exist mainly for SEC-DED (0.2 to 21.7 FIT per DRAM device in the one field study that quantified it); Chipkill/SDDC-class ECC reduces uncorrected errors by about 42x, and no field study found quantifies its silent-escape rate.

### Cited Findings
- Google fleet, 2009 (DDR1/DDR2/FB-DIMM era): "25,000 to 70,000 errors per billion device hours per Mbit" and "more than 8% of DIMMs affected by errors per year"; errors are "dominated by hard errors, rather than soft errors". These are correctable-error event rates. — [Schroeder, Pinheiro, Weber, SIGMETRICS 2009 (Google Research page)](https://research.google/pubs/dram-errors-in-the-wild-a-large-scale-field-study/)
- Same study: about 1.3% of machines per year see an uncorrectable error fleet-wide, 2% to 4% on some platforms (seen via search summary of the CACM version, not re-read in full). — [CACM version, 2011](https://cacmb4.acm.org/magazines/2011/2/104380-dram-errors-in-the-wild)
- Facebook/Meta fleet, 2015: error distribution is Pareto-like; the average error rate exceeds the median by about 55x; non-DRAM failures (memory controller, channel) cause a large share of errors (seen via search summary). — [Meza et al., DSN 2015 (IEEE Xplore)](https://ieeexplore.ieee.org/document/7266869)
- AMD/LANL/Sandia, 2015 (DDR3, two supercomputers, about 45 billion DRAM device-hours; read in full text): faults that SEC-DED could not even detect occurred at 21.7, 1.8 and 0.2 FIT per DRAM device for vendors A, B, C. At 288 devices per node this is 6048, 518 and 57.6 FIT per node. The authors conclude "SEC-DED ECC is poorly suited to modern DRAM subsystems" and state undetected errors can occur "at a rate of up to 20 FIT per DRAM device". 30% of such faults first produced a detectable 2-bit error; 70% did not. — [Sridharan et al., ASPLOS 2015](https://pages.cs.wisc.edu/~remzi/Classes/739/Web/Papers/memoryerrors-asplos15.pdf)
- Same paper: prior work shows chipkill-correct reduces the uncorrected error rate by 42x relative to SEC-DED; "no prior study has quantified the difference in undetected errors between SEC-DED and chipkill". A majority of DRAM faults are single-bit, with a "non-trivial minority" of large multi-bit (row, column, bank, chip) faults. — [Sridharan et al., ASPLOS 2015](https://pages.cs.wisc.edu/~remzi/Classes/739/Web/Papers/memoryerrors-asplos15.pdf)
- DDR4 field study (HPCA 2023, corrigendum 2024; several billion device-hours, two vendors): per search summary of the corrigendum, uncorrectable-fault rates under SEC-DED are about 17 to 23 FIT per device, 0 under Chipkill in that dataset, and about 4.4 to 5.7 FIT per device under the "bounded-fault" ECC used to model DDR5; SEC-DED is about 3x to 5x worse than bounded-fault ECC. The corrigendum states single-bit faults are more common than originally reported. Numbers were seen only via search summary; the abstract page itself confirms the corrigendum's nature but not the figures. — [Beigi et al., Corrigendum, arXiv 2408.15302](https://arxiv.org/abs/2408.15302)
- Intel Skylake/Cascade Lake server ECC (x4 SDDC) is a distance-4 code: "a four bit flip is enough for an undetectable ECC bypass, whereas two bit flips are sufficient to trigger incorrect ECC correction" (read in full text). — [Kamadan et al., ECC.fail, USENIX Security 2025](https://www.usenix.org/conference/usenixsecurity25/presentation/kamadan)

### Inferences
- Under SEC-DED, 57.6 to 6048 FIT per node corresponds to one undetectable-by-ECC memory fault per node roughly every 19 to 2,000 years (1e9 h / FIT). This is a DDR3-era figure and vendor-dependent; treat as order of magnitude only.
- Server platforms relevant here (Xeon/EPYC RDIMM with SDDC/Chipkill-class ECC, Arm Neoverse servers with comparable RAS) should sit well below the SEC-DED figure, but no measured silent-escape rate exists to cite.
- Memory faults are mostly persistent and spatially clustered, so the practical risk is not "a random flip during one signature" but "a bad region that corrupts every signature using it until the page is retired".

### Gaps
- No public DDR5 field study with measured (not modelled) uncorrectable or undetected rates was found.
- No per-DIMM-year silent-corruption rate for Chipkill/SDDC was found; the literature says it has not been quantified.
- The Schroeder UE figure and the Meza and HPCA 2023 numbers were not re-verified against full text in this session.

## 2. CPU silent data corruption ("mercurial cores")

### Takeaway
Defective CPUs that silently miscompute are found at roughly 1 per 1,000 to 1 per 3,000 processors across three hyperscalers, and about 1 in 30,000 slip past pre-production screening. On a defective core, errors can recur from 0.01 to hundreds of times per minute for a triggering workload, vector operations and hashing/checksum code are explicitly implicated, and vendors' own recommendation for critical code is redundant or self-checking computation.

### Cited Findings
- Google, 2021 (read in full text): "on the order of a few mercurial cores per several thousand machines – similar to the rate reported by Facebook". "Failures mostly appear non-deterministically at variable rate. Faulty cores typically fail repeatedly and intermittently, and often get worse with time". "In a multi-core processor, typically just one core fails, often consistently." Rates "vary by many orders of magnitude" across defective cores and depend on workload and frequency, voltage, temperature. Only "in just a few cases" can errors be reproduced deterministically. — [Hochschild et al., "Cores that don't count", HotOS 2021](https://sigops.org/s/conferences/hotos/2021/papers/hotos21-s01-hochschild.pdf)
- Same paper, crypto example: "A deterministic AES mis-computation, which was 'self-inverting': encrypting and decrypting on the same core yielded the identity function, but decryption elsewhere yielded gibberish." Other examples: corruptions in "load, store, vector, and coherence operations", repeated bit flips at a fixed bit position in strings, lock-semantics violations, kernel-state corruption. Google's test corpus includes "compression, hash, math, cryptography, copying" libraries. The same core showed errors in both data-copy and vector operations because they share hardware logic. — [Hochschild et al., HotOS 2021](https://sigops.org/s/conferences/hotos/2021/papers/hotos21-s01-hochschild.pdf)
- Same paper, mitigations: detection "naively seems to imply a factor of two of extra work" and correction "triple work (e.g. via triple modular redundancy)"; "certain computations are critical enough that we are willing to pay the overheads of double or even triple computation"; Google built "libraries with self-checking implementations of critical functions, such as encryption and compression" and uses "self-screening mechanisms in some cryptographic applications". — [Hochschild et al., HotOS 2021](https://sigops.org/s/conferences/hotos/2021/papers/hotos21-s01-hochschild.pdf)
- Meta, 2021: tests across "hundreds of thousands of machines" flagged "hundreds of CPUs"; observed over 18+ months and across CPU generations. — [Dixit et al., "Silent Data Corruptions at Scale", arXiv 2102.11245](https://arxiv.org/abs/2102.11245)
- Meta, 2022: SDC rate about "one fault within a thousand devices"; in-production testing (Ripple) reaches 70% of common coverage in about 15 days versus about 6 months for out-of-production testing (Fleetscanner); case study where (1.1)^53 returned 0 on a defective core. — [Dixit et al., "Detecting silent data corruptions in the wild", arXiv 2203.08989](https://ar5iv.labs.arxiv.org/html/2203.08989)
- Meta, July 2025: the roughly one-per-thousand-devices figure is restated for AI accelerators (seen via search summary). — [Meta Engineering, 2025](https://engineering.fb.com/2025/07/22/data-infrastructure/how-meta-keeps-its-ai-hardware-reliable/)
- Alibaba Cloud, 2023 (over one million processors; read in full text): "3.61‱ of the CPUs are identified to cause SDCs" (3.61 per 10,000). 3.262 per 10,000 are caught in pre-production testing (90.36% of faulty CPUs); 0.348 per 10,000 are found later in regular testing, some after passing several rounds. Rates by micro-architecture range from 0.082 to 9.29 per 10,000; every micro-architecture in the fleet had faulty parts. — [Wang et al., SOSP 2023](https://yangwang83.github.io/papers/sosp2023-Wang.pdf)
- Same paper, instruction classes: five vulnerable features are "arithmetic logic computation, vector operations, floating point calculation, cache coherency and transactional memory". A fault may affect one physical core or all cores. Production incidents included a faulty "checksum-calculation related instruction" and "defective hashing calculation in a faulty processor" corrupting a hash-map-based metadata service. — [Wang et al., SOSP 2023](https://yangwang83.github.io/papers/sosp2023-Wang.pdf)
- Same paper, repeatability: for a failing (testcase, processor) pair, occurrence frequency ranges "from as low as 0.01 times per minute to as high as hundreds of times per minute. In 51.2% of the settings, the occurrence frequency is higher than once per minute". Frequency rises exponentially with core temperature on 6 of 27 studied processors; some errors appear only above a threshold (one case: only above 59 C). Bit flips tend to recur at fixed positions for a given setting; 51.08% of flips are 0 to 1 overall. One faulty processor caused 26 invalid-data errors in about 4.5 hours in a production service. — [Wang et al., SOSP 2023](https://yangwang83.github.io/papers/sosp2023-Wang.pdf)
- Real-world evidence that faulty signatures leak from deployed systems: a passive scan found thousands of invalid RSA SSH signatures and recovered 189 private host keys; secondary sources disagree on dataset size (5.2 billion SSH records with 590,000+ invalid signatures per The Register; other counts elsewhere). Most came from specific embedded implementations lacking a verify-after-sign check; the authors recommend validating signatures before sending. — [Ryan et al., CCS 2023 (MIT DSpace)](https://dspace.mit.edu/handle/1721.1/153136); [The Register, 2023](https://www.theregister.com/2023/11/14/passive_ssh_key_compromise/)

### Inferences
- The three hyperscaler figures agree within about 3x: roughly 0.03% to 0.1% of CPUs are defective at some point; after vendor-plus-operator screening about 0.003% remain latent (Alibaba). A small operator without a fleet-screening programme should assume the unscreened figure.
- A SLH-DSA signer is nearly pure hashing, typically using SHA extensions or vectorised Keccak/SHA-2, which falls squarely in implicated classes (vector, arithmetic logic, "hashing"). No report names SHA-NI, AArch64 SHA2/SHA3 or Keccak instructions specifically.
- Errors on a bad core are recurring and partly data- and temperature-dependent. This is the worst case for SLH-DSA: a pinned signer on a defective core would emit many faulty signatures, and fault attacks on SLH-DSA need only a small number of them.
- Recompute-on-a-different-core or verify-after-sign matches hyperscaler practice. Re-running on the same core is weaker: the AES example shows same-core errors can be deterministic and self-consistent.

### Gaps
- No public Intel, AMD or OCP Server Resilience workstream document with quantitative rates was retrieved in this session.
- No AArch64-server-specific SDC prevalence data was found; Alibaba does not break out results by ISA in the passages read.
- No documented SDC case specific to SHA-2, SHAKE or hash-based signatures was found.

## 3. Rowhammer state of the art, 2020 to 2026

### Takeaway
Every in-DRAM mitigation generation shipped so far has been bypassed: all 40 tested DDR4 DIMMs (Blacksmith, 2021), all 15 tested SK Hynix DDR5 UDIMMs and all 10 SK Hynix DDR5 RDIMMs (Phoenix, 2025), and DDR4 ECC servers (ECC.fail, 2025). Attacks still require attacker code running on the same physical host, typically minutes on client hardware and hours on ECC servers, and the ECC-server attack leaves correctable-error log entries.

### Cited Findings
- TRRespass (2020): TRR-bypassing patterns on 13 of 42 DDR4 modules (paper figure; one news report says 14 of 40). — [Frigo et al., arXiv 2004.01807](https://arxiv.org/pdf/2004.01807)
- Blacksmith (2021/S&P 2022): bit flips on "all 40" recently purchased DDR4 DIMMs from Samsung, Micron and SK Hynix (seen via search summary). — [SecurityWeek, 2021](https://www.securityweek.com/blacksmith-rowhammer-fuzzer-bypasses-existing-protections)
- Half-Double (Google, 2021): Rowhammer effects propagate beyond adjacent rows (distance 2), weakening guard-row defences. — [Google Security Blog, 2021](https://security.googleblog.com/2021/05/introducing-half-double-new-hammering.html?m=1)
- ZenHammer (USENIX Security 2024): flips on 7 and 6 of 10 DDR4 devices on AMD Zen 2 and Zen 3; first DDR5 flips, on 1 of 10 DDR5 DIMMs (Zen 4, Ryzen 7 7700X). — [Jattke et al., USENIX Security 2024](https://www.usenix.org/conference/usenixsecurity24/presentation/jattke)
- Phoenix (disclosed September 2025, IEEE S&P 2026, CVE-2025-6202; read in full text): flips on "all 15 DDR5 UDIMMs" from SK Hynix on an AMD Zen 4 desktop with default settings, and on "all 10 SK Hynix DDR5 RDIMMs" using an FPGA tester (server RDIMMs were not attacked from a commodity server CPU). Root via PTE corruption "in as little as 109 seconds"; average time to first exploitable flip 2 min 36 s (PTE, 15 of 15), 6 min 20 s (RSA-2048 key of a co-located VM, 11 of 15), 36 min 55 s (sudo binary, 5 of 15). Attacker model: unprivileged local code. On-die ECC did not prevent exploitation. Tripling refresh rate stopped it at 8.4% SPEC2017 overhead. Extending to Micron or Samsung is estimated to need similar reverse-engineering effort (about 2 person-years were spent on SK Hynix). — [Jattke et al., Phoenix, S&P 2026](https://comsec-files.ethz.ch/papers/phoenix_sp26.pdf)
- Affected SK Hynix DDR5 production window January 2021 to December 2024; CVSS 7.1 (seen via search summary). — [NVD CVE-2025-6202](https://nvd.nist.gov/vuln/detail/CVE-2025-6202)
- ECCploit (disclosed 2018, S&P 2019): DDR3 ECC servers (Intel Haswell/Sandy Bridge Xeon, AMD Opteron); three flips in one ECC word evade SEC-DED; a timing side channel on ECC correction lets the attacker find flips one at a time without crashing; 32 minutes to one week; works from an unprivileged shell after offline study of similar hardware. — [VUSec ECCploit page](https://www.vusec.net/projects/eccploit/)
- ECC.fail (USENIX Security 2025; read in full text): first end-to-end Rowhammer on Intel Skylake/Cascade Lake servers with Hynix DDR4 ECC RDIMMs in default BIOS configuration. Flips inducible on all 30 DIMMs by FPGA, "24 of them being vulnerable to hammering on server platforms". An architecturally visible flip "within about 2.5 hours on average" on an idle system with no crash or machine check; about 10 hours with SPEC2017 running, and 5 of 10 such runs crashed the machine. The attack generates correctable errors "reported and logged by both the motherboard management system (IPMI) and OS kernel EDAC", so "our attack is detectable if system logs are being monitored". Demonstrated by flipping an RSA public key so the server accepts forged signatures. Intel and the DIMM vendor "considered the issue to be out of scope". AMD servers and DDR5 are listed as future work. — [Kamadan et al., ECC.fail](https://www.usenix.org/conference/usenixsecurity25/presentation/kamadan)
- rhoHammer (MICRO 2025): revives DDR4 flips on Intel Alder/Raptor Lake via prefetch-based hammering; 6 of 7 DDR4 UDIMMs; PTE exploit in about 3 min 8 s (Alder Lake) and 51 s (Raptor Lake); no effective pattern found on the authors' DDR5 systems; desktop only, no server or cloud evaluation. — [rhoHammer, arXiv 2510.16544](https://arxiv.org/html/2510.16544)
- Cross-VM: HyperHammer (ASPLOS 2025) escapes KVM isolation but the authors call it closer to a proof of concept; expected runtime "measured in months" (seen via search summary). — [HyperHammer paper](https://zhexwang.github.io/papers/hyperhammer.pdf)
- Hypervisor mitigations: Siloz (SOSP 2023, Microsoft/Michigan) places each VM in its own DRAM subarray group, within plus or minus 0.5% of baseline performance; Citadel uses guard rows. A 2025 simulation study found both mitigate inter-VM Rowhammer in tested configurations. — [Siloz, Microsoft Research](https://microsoft.com/en-us/research/?p=970014); [arXiv 2506.07190](https://arxiv.org/html/2506.07190v1)
- GPU memory: GPUBreach (April 2026) flips GDDR6 bits to corrupt GPU page tables; AWS, Microsoft and Google were notified; ECC helps but multi-bit patterns can still cause silent corruption (seen via search summary). — [SecurityWeek, 2026](https://www.securityweek.com/gpubreach-root-shell-access-achieved-via-gpu-rowhammer-attack/)
- 2026 work continues on characterising CPU-level DDR5 countermeasures and per-row counter defences (titles only seen). — [MChammer, ACM](https://dl.acm.org/doi/10.1145/3830454.3846790); [PVAC, arXiv 2604.20576](https://arxiv.org/pdf/2604.20576)

### Inferences
- Common attacker requirements across all of these: native or VM code execution on the same physical machine sharing DIMMs with the victim; knowledge of or offline profiling on similar DIMMs; and a way to place victim data on a vulnerable row (memory massaging). None works over the network alone.
- Fraction of vulnerable DIMMs should be assumed high for DDR4 (near 100% of client DIMMs; 80% of tested Hynix server RDIMMs from a server CPU) and for 2021 to 2024 SK Hynix DDR5. For Samsung/Micron DDR5 and for DDR5 with PRAC, public exploitation from commodity CPUs had not been shown in the sources found.
- No source found demonstrates Rowhammer against a victim in a public AWS, Azure or GCP instance.

### Gaps
- No Rowhammer study on AArch64 server platforms (Ampere, Graviton, Neoverse) was found; ARM work located is mobile/ARMv8-A client only.
- No production-fleet measurements of cloud-provider Rowhammer exposure were found; providers' deployed mitigations are not publicly quantified.
- No end-to-end DDR5 RDIMM attack from a commodity server CPU with rank-level ECC enabled was found through December 2026; the search for 2026 results was not exhaustive.

## 4. SLasH-DSA (arXiv 2509.13048): preconditions and realism

### Takeaway
SLasH-DSA is a real end-to-end universal forgery against OpenSSL 3.5.1 SLH-DSA, but it was demonstrated only on a 2015-era desktop with a single non-ECC DDR4 DIMM, and requires same-core co-location, heavy CPU contention to slow the signer, control over when the victim allocates its stack, and one to eight hours of hammering. Those conditions are far from a dedicated ECC signing server and only partly met in a shared VM.

### Cited Findings
(All from the paper, read in full text. Exponents in its Table 2 were reconstructed from text extraction and should be re-checked against the PDF.) — [Boy, Purnal, Pätschke, Wilke, Eisenbarth, arXiv 2509.13048](https://arxiv.org/abs/2509.13048)
- Hardware: "Intel i5-6400 CPU and a single G.Skill AEGIS 16 GB DDR4-2133 DIMM", Ubuntu 20.04.6, kernel 6.8.12, default settings. No ECC memory was tested. The authors state "newer hardware incorporates novel Rowhammer defenses" and that future work should test more recent configurations. — [arXiv 2509.13048](https://arxiv.org/abs/2509.13048)
- Threat model (online phase): attacker runs user-level code on the target, has high-resolution timers, "The target system uses DDR4 memory, possibly with TRR mitigation", attacker can "co-locate their code with the victim on the same logical CPU core", and "can influence when the victim process allocates the memory for the targeted data structure", for example via fork-on-connection or swapping under memory pressure. An offline phase assumes "unfettered access to a replicated target system". — [arXiv 2509.13048](https://arxiv.org/abs/2509.13048)
- Target: stack data in OpenSSL's XMSS tree computation (the `lnode` buffer); any fault during an XMSS computation corrupts the root, which the next layer's WOTS+ key then signs, enabling the grafting-tree attack. — [arXiv 2509.13048](https://arxiv.org/abs/2509.13048)
- Performance degradation is required: the attacker runs "as little as 15 workers for the 'small' variants ... and 63 workers for the 'fast' variants" of the `stress` tool on the victim's core. Signature collection then runs at "approximately 95 to 1917 signatures per hour". — [arXiv 2509.13048](https://arxiv.org/abs/2509.13048)
- Results: deterministic SLH-DSA-SHAKE-128f forged after one hour of hammering plus 151 s post-processing (1,683 signatures collected, 3 faulted). Randomized SHAKE-192f forged after eight hours plus 1,417 s (4,137 signatures, 209 faulted). Randomized SHA2-128s also practical (1,503 signatures, 37 faulted, 3,781 s). For several parameter sets too few faulted signatures were collected, or grafting cost was infeasible (for example about 2^85.85 hashes for randomized SHAKE-128f). — [arXiv 2509.13048](https://arxiv.org/abs/2509.13048)
- Deterministic signing "is not the default setting in OpenSSL" and is markedly more exposed. — [arXiv 2509.13048](https://arxiv.org/abs/2509.13048)
- Disclosure: reported to OpenSSL 4 August 2025; OpenSSL replied that "fault attacks are outside of OpenSSL's threat model". — [arXiv 2509.13048](https://arxiv.org/abs/2509.13048)
- Countermeasure assessment: "the best current solution to protect the scheme is redundancy, where (parts of) the signature is verified by duplicate computation"; caching countermeasures are partial or ineffective. ECC "can detect and correct bit flips" but "may be ineffective against certain Rowhammer attacks". — [arXiv 2509.13048](https://arxiv.org/abs/2509.13048)

### Inferences
- Dedicated single-tenant signing server (ECC RDIMMs, no untrusted local code): the attack's first precondition, unprivileged attacker code on the same host and core, is absent. An attacker who already has local code execution on a signing host usually has cheaper options. Even then, ECC.fail-style hammering needs hours per flip and produces logged correctable errors, versus the many well-placed flips SLasH-DSA collected on non-ECC DDR4.
- Shared cloud VM: same-host placement is plausible, but same-logical-core co-location with a different tenant's vCPU, saturating that core with 15 to 63 workers, and steering the victim's stack page onto a templated row across a hypervisor boundary are not demonstrated. Server ECC and provider isolation raise the bar further. Residual risk is non-zero and hard to quantify.
- Client or desktop device (non-ECC DDR4/DDR5, attacker code such as a sandboxed app): closest to the demonstrated setting and the realistic deployment for this attack.
- Signers that spawn a process per request, run under memory pressure, or sign deterministically match the paper's favourable conditions; long-lived pinned processes with randomized signing match its unfavourable ones.

### Gaps
- No replication on ECC memory, DDR5, AMD, AArch64 or inside VMs was found.
- The number of flips per hour achieved on the test DIMM and the success rate across repeated trials were not extracted.

## 5. Other software-induced fault vectors: undervolting and clock manipulation

### Takeaway
Software undervolting and clock attacks need kernel-level control of voltage or frequency interfaces, so they matter only where the OS or hypervisor is the adversary (SGX, TDX, SEV, TrustZone). Vendor interfaces have been progressively locked since 2019, and for a signer whose threat model trusts its own kernel they add no new attacker capability.

### Cited Findings
- Plundervolt (2019, CVE-2019-11157) used Intel's software voltage interface to fault SGX enclave cryptography; the attacker needs root on the host OS; Intel's fix locks voltage at default, and a system without SGX enabled or with voltage locked "is not vulnerable" (seen via search summary). — [Plundervolt paper](https://www.gruss.cc/files/plundervolt.pdf); [Tom's Hardware, 2019](https://www.tomshardware.com/news/plundervolt-new-attack-targets-intels-overclocking-mechanisms)
- CLKSCREW (2017) abused software-exposed frequency and voltage regulators on ARM devices to break TrustZone (seen via search summary). — [TechTarget summary](https://www.techtarget.com/news/Plundervolt/837529/)
- VoltPillager (2021) bypasses the software fix by physically injecting commands on the SVID bus between CPU and regulator; it requires hardware access. — [VoltPillager paper](https://research.birmingham.ac.uk/files/108548749/VoltPillager.pdf)
- Intel, January 2026: "software undervolting interfaces are now being increasingly locked down" (overclocking mailbox MSR 0x150 restrictions, Undervolt Protection). Intel is studying "software-based thermal glitching" as a possible substitute and says of its feasibility "we don't know yet"; rapid thermal spikes did not produce glitches. Servers are not discussed. — [Intel security blog, 2026](https://www.intel.com/content/www/us/en/security/security-practices/blogs/software-based-thermal-glitching.html)
- Software fault attacks on AMD SEV continue from a malicious-host position: CacheWarp (SEV-ES/SNP) and StackWarp (reported January 2026, requires SMT, firmware fix needed) (seen via search summary). — [The Register, 2026](https://www.theregister.com/2026/01/15/stackwarp_bug_amd_cpus/)

### Inferences
- These attacks are relevant to a signing service only if it runs inside a TEE on an untrusted host and relies on the TEE for key protection. On a self-operated or ordinary cloud VM, an attacker with the required privilege already controls the signer.
- Guest VMs in public clouds have no access to host voltage or clock controls, so a co-tenant cannot use this vector.

### Gaps
- V0LTpwn details and any AArch64 server-specific undervolting results were not retrieved.
- No evidence was found either way on thermal glitching against server parts.

## 6. Do confidential-computing memory protections detect or prevent Rowhammer flips?

### Takeaway
Only cryptographic memory integrity (a per-cache-line MAC, as in Intel TDX's "Ci" mode) detects Rowhammer flips, and it is optional and traded against RAS; logical integrity does not. AMD's answer for SEV-SNP is "keep ECC enabled", and no source found shows Arm CCA providing cryptographic integrity against DRAM flips.

### Cited Findings
- Intel TDX supports two modes: Logical Integrity (Li) and Cryptographic Integrity (Ci). Ci stores a 28-bit MAC per cache line in the ECC bits and "can detect modifications made by direct physical access to the memory or bit flips, such as the Rowhammer attack, which Li cannot detect" (seen via search summary). — [Intel TDX Demystified, arXiv 2303.15540](https://arxiv.org/pdf/2303.15540)
- Intel describes cryptographic memory integrity as giving stronger properties "with a trade-off against RAS"; Ubuntu's and Dell's TDX enablement guides instruct operators to disable TME-MT/global memory integrity on Sapphire Rapids-era hosts (seen via search summary). — [Intel support article](https://www.intel.com/content/www/us/en/support/articles/000101754.html); [Ubuntu TDX guide](https://ubuntu.com/server/docs/how-to/virtualisation/intel-tdx/)
- AMD SEV-SNP: researchers used Rowhammer to corrupt the Reverse Map Table that enforces SNP memory access control, on a platform with ECC disabled; AMD's mitigation guidance is to keep ECC enabled (seen via search summary; the bulletin page timed out on direct fetch). — [AMD-SB-3064](https://www.amd.com/en/resources/product-security/bulletin/amd-sb-3064.html)
- AMD published a separate bulletin for Phoenix on DDR5. — [AMD-SB-7048](https://www.amd.com/en/resources/product-security/bulletin/amd-sb-7048.html)
- Arm CCA "guarantees the confidentiality and integrity of Realm code and data in use" against software; nothing found addresses DRAM disturbance (seen via search summary). — [CACM, "Elevating Security with Arm CCA"](https://cacm.acm.org/practice/elevating-security-with-arm-cca)

### Inferences
- In commonly documented TDX deployments the integrity mode in use is logical, which means a Rowhammer flip in TD memory is caught only by ordinary ECC, not by TDX itself.
- A flip in AES-XTS-encrypted memory without integrity decrypts to a pseudo-random 16-byte block rather than a single-bit change. That defeats precise bit-level exploits but still yields a fault, and SLH-DSA fault attacks need only "some corruption during an XMSS computation", so encryption alone does not protect a hash-based signer.
- Confidential computing should not be counted as a Rowhammer countermeasure unless cryptographic integrity is confirmed enabled on the specific platform.

### Gaps
- Which integrity mode each major cloud enables for TDX instances was not found.
- No primary source on SEV-SNP or Arm CCA memory integrity against DRAM flips was read in full; no Rowhammer demonstration against a TDX guest was found.

## 7. Physical glitching (out of scope for data-centre servers)

### Takeaway
Voltage, clock, EM and laser glitching are the original demonstrated route to SLH-DSA forgery, but they need hands-on access to the board and are a concern for HSMs, tokens and embedded signers rather than racked servers.

### Cited Findings
- Prior SPHINCS+/SLH-DSA grafting attacks used "a hardware-supported clock glitching attack focused on embedded devices"; in Genêt's practical attack on SHAKE-256s, glitching succeeded in all five trials with 1,024 collected signatures per trial. — [SLasH-DSA, arXiv 2509.13048](https://arxiv.org/abs/2509.13048)
- VoltPillager shows physical voltage-bus injection works on fully patched Intel systems, and its authors say mitigation "is not straightforward". — [VoltPillager paper](https://research.birmingham.ac.uk/files/108548749/VoltPillager.pdf)
- AMD has a bulletin on physical memory fault injection on DDR5 (title only seen). — [AMD-SB-3048](https://www.amd.com/en/resources/product-security/bulletin/amd-sb-3048.html)

### Inferences
- For a data-centre signer, physical glitching reduces to the facility's physical-security and insider-threat model; software countermeasures that catch accidental faults also raise its cost.

### Gaps
- Not researched further, by design.

## 8. Putting it together: probability that one signing operation (1 to 300 ms, a few hundred KB) suffers an undetected fault

### Takeaway
On healthy ECC hardware an undetected memory fault during a single signature is negligible (extrapolated at roughly 1e-14 or lower per signature); the dominant accidental risk is a defective CPU core, where a triggering workload can corrupt on the order of 1e-7 to nearly 1 of signatures. Fleet-wide, CPU SDC outweighs ECC-escaping memory faults by many orders of magnitude, and it is correlated, not independent, across signatures. No published back-of-envelope estimate for cryptographic workloads was found.

### Cited Findings
- Inputs used below: 25,000 to 70,000 errors per billion device-hours per Mbit without correction — [Schroeder et al. 2009](https://research.google/pubs/dram-errors-in-the-wild-a-large-scale-field-study/); 0.2 to 21.7 FIT per DRAM device undetectable by SEC-DED — [Sridharan et al. 2015](https://pages.cs.wisc.edu/~remzi/Classes/739/Web/Papers/memoryerrors-asplos15.pdf); 3.61 per 10,000 CPUs defective, 0.348 per 10,000 escaping pre-production tests, and 0.01 to hundreds of errors per minute on a failing setting — [Wang et al. 2023](https://yangwang83.github.io/papers/sosp2023-Wang.pdf); about 1 per 1,000 devices — [Dixit et al. 2022](https://ar5iv.labs.arxiv.org/html/2203.08989).
- Google reports that detecting CPU errors costs about a factor of two in work and that it accepts double or triple computation for critical code, with self-checking encryption libraries. — [Hochschild et al. 2021](https://sigops.org/s/conferences/hotos/2021/papers/hotos21-s01-hochschild.pdf)
- Faulty signatures have been harvested passively from deployed systems lacking verify-after-sign (189 RSA SSH host keys recovered). — [Ryan et al., CCS 2023](https://dspace.mit.edu/handle/1721.1/153136)

### Inferences
All figures in this subsection are this researcher's extrapolations from the cited inputs.

- Memory, no ECC (fleet-average, 2009-era rates): 300 KB is about 2.4 Mbit, giving 6e-5 to 1.7e-4 error events per hour over the footprint. Per signature: about 5e-9 to 1.4e-8 at 300 ms, about 2e-11 to 5e-11 at 1 ms. The fleet mean is dominated by a minority of bad DIMMs (mean about 55x median per Meza), so a healthy DIMM is far lower and a bad one far higher.
- Memory, SEC-DED, undetected: taking 0.2 to 21.7 FIT per device and a 300 KB footprint as roughly 1.5e-4 to 2.3e-3 of one device (16 Gb down to 1 Gb parts, an assumption), the per-signature probability is about 2.5e-18 to 4e-15 at 300 ms and about 1e-20 to 1.4e-17 at 1 ms. Area scaling is crude because multi-bit faults are row, column or chip structured.
- Memory, Chipkill/SDDC: lower than SEC-DED by an unquantified factor; treat as below 1e-15 per signature. At one million signatures per day, that is under one expected event per several million years.
- Defective core, workload triggers the defect: at 0.01, 1 and 100 errors per minute the per-signature probability is about 5e-5, 5e-3 and 0.5 at 300 ms, and about 1.7e-7, 1.7e-5 and 1.7e-3 at 1 ms. About half of failing settings exceeded one error per minute. These rates come from tests chosen because they fail; a signer may or may not exercise the defective logic, so these are conditional upper-range figures.
- Unconditional, unscreened hardware: P(defective CPU) of about 3.5e-5 to 1e-3, times the chance the signer runs on the affected core (often 1 of N cores), times the trigger probability. Example: 1e-4 x 1/32 x 5e-3 is about 1.6e-8 per 300 ms signature. Plausible span is roughly 1e-12 to 1e-6. The more useful statement is per machine: roughly 1 in 1,000 to 1 in 30,000 signing hosts will, at some point, have a core that miscomputes repeatedly.
- Attacker-induced, healthy ECC server, no untrusted local code: no demonstrated path; effectively bounded by the probability of prior host compromise. With untrusted co-located code on the same host: hours per flip on DDR4 ECC servers with log evidence; minutes on non-ECC client DDR4 and 2021 to 2024 SK Hynix DDR5.
- Decision implication: because SLH-DSA forgery needs only a few faulty signatures over the same WOTS+ instance and faulty cores fail repeatedly, the rare-event arithmetic understates risk. The cost comparison is one bad host in thousands silently leaking forgeable material versus roughly 2x signing cost for recompute-and-compare (ideally on a different core), which is the mitigation both the SLasH-DSA authors and Google recommend for critical computations.
- Note for SLH-DSA specifically: ordinary verification of a faulted signature may still succeed, since the faulty root is validly signed by the next layer, which is why the literature recommends duplicate computation and comparison. This follows from the SLasH-DSA attack description ("From the point of view of the signature verifier, the grafted tree appears valid") and should be confirmed by whoever covers countermeasures.

### Gaps
- No published per-operation fault-probability estimate for a cryptographic signing workload was found.
- No measured silent-error rate for DDR5 with on-die plus rank-level ECC exists publicly, so the memory figures rest on DDR3-era data.
- Whether SHA-NI, AArch64 SHA2/SHA3 or AVX2/AVX-512/NEON/SVE hashing paths are over- or under-represented among defective-core failures is unknown.
