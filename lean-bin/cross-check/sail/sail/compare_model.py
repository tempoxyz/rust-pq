#!/usr/bin/env python3
"""Compare Sail outputs; rebase only source-location path prefixes."""
from pathlib import Path
import sys

reference, regenerated = map(Path, sys.argv[1:3])
arm_root, sail_lib = (s.encode() for s in sys.argv[3:5])


def files(root):
    return {p.relative_to(root) for p in root.rglob("*")
            if p.is_file() and ".lake" not in p.parts and p.suffix != ".log"}


expected = files(reference)
actual = files(regenerated)
if expected != actual or not expected:
    sys.exit(f"Sail output inventory differs: {sorted(expected ^ actual)}")
for name in sorted(expected):
    data = (regenerated / name).read_bytes()
    # The upstream AST records $include_{start,end} locations, and the
    # translation retains source locations in assertion messages.
    data = data.replace(arm_root + b"/arm-v9.4-a/src/", b"/home/ubuntu/work/sail-arm/arm-v9.4-a/src/")
    data = data.replace(sail_lib + b"/", b"/home/ubuntu/.opam/sail/bin/../share/sail/lib/")
    if data != (reference / name).read_bytes():
        sys.exit(f"Sail regeneration mismatch: {name}")
print(f"Sail: {len(expected)} generated files match after rebasing source locations")
