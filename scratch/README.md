Scratch tools and results from the signing/verification performance work.
Not for merging; this branch is a backup.

tools/prof20.rs      one operation of one set in a loop (API-hardening branch API)
tools/levers.rs      plain vs cached signing (main branch API)
tools/paired.py      interleaved base/head timing of the prof driver
tools/count.py       patch that counts scalar and 8-lane Keccak calls
tools/shani          interleaved SHA-NI streams, ns per hash
tools/kk             8-lane Keccak round variants
tools/blk            one sequential block of SHA-512, SHA-256, Keccak: RustCrypto vs AWS-LC
results/             paired benchmark of perf/f-set-signing against the x86 bench branch
