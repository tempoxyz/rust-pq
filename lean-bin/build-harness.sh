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
expected=70a6f9e5268d1894321fe38dea1de734311c82de4ca63a92e731e42770cc2665
actual=$(sha256sum "$built" | awk '{print $1}')
if [ "$actual" != "$expected" ]; then
  echo "slhdsa-harness ELF hash mismatch: expected $expected, got $actual" >&2
  exit 1
fi
cp "$built" bin/slhdsa-harness.elf
echo "OK: slhdsa-harness.elf ($actual)"
