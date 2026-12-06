Interleaved one-core timing, 7 rounds, medians. Base = API-hardening branch head e44de182, head = perf/serial-path f54d13ca. AMD EPYC 4244P, platform-sha2 feature.

| Set | Op | Base (us) | Head (us) | Change |
|---|---|---:|---:|---:|
| sha2_128s | keygen | 3287.9 | 3290.4 | +0.1% |
| sha2_128s | sign | 25667.9 | 25710.3 | +0.2% |
| sha2_128s | verify | 35.9 | 35.9 | +0.0% |
| sha2_128f | keygen | 54.1 | 54.2 | +0.2% |
| sha2_128f | sign | 1557.2 | 1515.7 | **-2.7%** |
| sha2_128f | verify | 101.4 | 101.3 | -0.1% |
| sha2_192s | keygen | 5121.9 | 5122.2 | +0.0% |
| sha2_192s | sign | 55754.9 | 53579.7 | **-3.9%** |
| sha2_192s | verify | 75.6 | 75.9 | +0.4% |
| sha2_192f | keygen | 80.0 | 80.0 | +0.0% |
| sha2_192f | sign | 2848.1 | 2598.3 | **-8.8%** |
| sha2_192f | verify | 186.3 | 186.8 | +0.3% |
| sha2_256s | keygen | 3416.0 | 3417.2 | +0.0% |
| sha2_256s | sign | 53533.6 | 50454.5 | **-5.8%** |
| sha2_256s | verify | 116.0 | 106.3 | **-8.4%** |
| sha2_256f | keygen | 213.3 | 213.7 | +0.2% |
| sha2_256f | sign | 5455.8 | 5101.3 | **-6.5%** |
| sha2_256f | verify | 201.7 | 200.6 | -0.5% |
| shake_128s | keygen | 11777.0 | 11782.7 | +0.0% |
| shake_128s | sign | 90379.2 | 90238.3 | -0.2% |
| shake_128s | verify | 119.2 | 119.6 | +0.3% |
| shake_128f | keygen | 182.5 | 184.3 | +1.0% |
| shake_128f | sign | 4671.9 | 4398.0 | **-5.9%** |
| shake_128f | verify | 322.2 | 320.2 | -0.6% |
| shake_192s | keygen | 17048.5 | 17047.1 | -0.0% |
| shake_192s | sign | 159545.6 | 159246.9 | -0.2% |
| shake_192s | verify | 167.9 | 170.5 | +1.5% |
| shake_192f | keygen | 266.4 | 271.7 | +2.0% |
| shake_192f | sign | 7688.9 | 7233.1 | **-5.9%** |
| shake_192f | verify | 471.2 | 484.8 | **+2.9%** |
| shake_256s | keygen | 11392.8 | 11450.3 | +0.5% |
| shake_256s | sign | 140179.6 | 140089.2 | -0.1% |
| shake_256s | verify | 249.2 | 249.9 | +0.3% |
| shake_256f | keygen | 714.2 | 705.1 | -1.3% |
| shake_256f | sign | 15014.8 | 14760.9 | -1.7% |
| shake_256f | verify | 476.6 | 476.9 | +0.1% |
