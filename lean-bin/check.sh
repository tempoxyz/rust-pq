#!/usr/bin/env bash
# Reproduce the whole-program fetch tree and the shared SHA-256 slices.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -I -B gen/text_lean.py bin/slhdsa-harness.elf "$out/Text.lean"
cmp Harness/Text.lean "$out/Text.lean"
python3 -I -B gen/portable.py --check
./check-proof.sh primary
