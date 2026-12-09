#!/bin/sh
# Regenerate every committed Charon + Aeneas translation of the Rust crates and fail if any
# differs from what is committed: the default and hw-sha2 builds, their constant-time copies,
# and the RustCrypto-style adapter. Needs the toolchain under .tools/aeneas
# (scripts/setup-aeneas.sh). The hw-sha2 translation depends on the target architecture and
# is committed as extracted on aarch64.
set -eu
cd "$(dirname "$0")/.."
./scripts/extract.sh
./scripts/extract-hw.sh
./scripts/ct-gen.sh
./scripts/ct-gen.sh hw
./scripts/check-compat-proof.sh --extract
git diff --exit-code -- \
  lean/Slhdsa/Funs.lean lean/Slhdsa/Types.lean \
  lean-hw/Slhdsa/Funs.lean lean-hw/Slhdsa/Types.lean \
  lean/Ct/Funs.lean lean-hw/Ct/Funs.lean \
  lean/Facade/Funs.lean lean/Facade/Types.lean \
  || { echo "Committed translations are stale: run scripts/check-translations.sh and commit the result." >&2; exit 1; }
python3 scripts/check-prehash-digest.py --translations-only
echo "Committed translations match the Rust sources."
