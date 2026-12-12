#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
repo_root=$(cd .. && pwd)
export CARGO_BUILD_JOBS=1
(
  cd elf-harness
  RUSTFLAGS="-C strip=symbols --remap-path-prefix=$HOME=/home/build --remap-path-prefix=$repo_root=/src" \
    cargo build --release --locked
)
built=elf-harness/target/aarch64-unknown-none/release/slhdsa-harness
expected=7a63c67234cd4781e44d2bc0aebc9d7823054b21e90abf4aa2091143b019810c
actual=$(sha256sum "$built" | awk '{print $1}')
if [ "$actual" != "$expected" ]; then
  echo "slhdsa-harness ELF hash mismatch: expected $expected, got $actual" >&2
  exit 1
fi
cp "$built" bin/slhdsa-harness.elf
echo "OK: slhdsa-harness.elf ($actual)"
