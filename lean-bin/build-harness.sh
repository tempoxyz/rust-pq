#!/bin/sh
# Rebuild the harness executable and check it matches the hash pinned in Harness/Elf.lean.
set -eu
cd "$(dirname "$0")/elf-harness"
cargo build --release --locked
elf=target/aarch64-unknown-none/release/slhdsa-harness
want=$(grep -o 'sha256 "[0-9a-f]*"' ../Harness/Elf.lean | cut -d'"' -f2)
if command -v sha256sum >/dev/null; then got=$(sha256sum "$elf" | cut -d' ' -f1)
else got=$(shasum -a 256 "$elf" | cut -d' ' -f1); fi
[ "$got" = "$want" ] || { echo "hash mismatch: got $got, pinned $want"; exit 1; }
cmp -s "$elf" ../bin/slhdsa-harness.elf || { echo "bin/slhdsa-harness.elf differs from the build"; exit 1; }
echo "ok: $elf matches the pinned hash"
