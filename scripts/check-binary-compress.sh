#!/usr/bin/env bash
# Retargeting gate: the only ELF is the pinned freestanding SLH-DSA harness.
# The separate binary job rebuilds that ELF with both pinned Rust toolchains.
set -euo pipefail
cd "$(dirname "$0")/.."
L=lean-bin/cross-check
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -I -B lean-bin/gen/portable.py --check
(cd "$L" && lake build RpqBinary.Model)
python3 -I -B scripts/binary-compress/gen.py "$out/Program.lean" "$L"
diff -u "$L/RpqBinary/Program.lean" "$out/Program.lean"
lean-bin/check-proof.sh rpq
