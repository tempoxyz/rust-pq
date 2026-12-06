#!/usr/bin/env python3
"""Interleaved base/head timing of the profiling driver: paired.py <base prof> <head prof> <rounds>."""
import statistics, subprocess, sys
base, head, rounds = sys.argv[1], sys.argv[2], int(sys.argv[3])
SETS = ["sha2_128s", "sha2_128f", "sha2_192s", "sha2_192f", "sha2_256s", "sha2_256f",
        "shake_128s", "shake_128f", "shake_192s", "shake_192f", "shake_256s", "shake_256f"]
def iters(s, op):
    if op == "verify": return 4000
    if s.endswith("f"): return 200 if op == "sign" else 2000
    return 6 if op == "sign" else 40
def run(binary, s, op):
    out = subprocess.check_output(["taskset", "-c", "2", binary, s, op, str(iters(s, op))], text=True)
    return float(out.split()[2])
print("| Set | Op | Base (us) | Head (us) | Change |")
print("|---|---|---:|---:|---:|")
for s in SETS:
    for op in ("keygen", "sign", "verify"):
        b, h = [], []
        for r in range(rounds):
            for which in ((base, b), (head, h)) if r % 2 == 0 else ((head, h), (base, b)):
                which[1].append(run(which[0], s, op))
        mb, mh = statistics.median(b), statistics.median(h)
        d = 100 * (mh / mb - 1)
        mark = "**" if abs(d) >= 2 else ""
        print(f"| {s} | {op} | {mb:.1f} | {mh:.1f} | {mark}{d:+.1f}%{mark} |", flush=True)
