#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
repo_root=$(cd .. && pwd)
export CARGO_BUILD_JOBS=1
(
  cd driver
  RUSTFLAGS="-C linker=rust-lld -C target-feature=+crt-static -C strip=symbols --remap-path-prefix=$HOME=/home/build --remap-path-prefix=$repo_root=/src" \
    cargo build --release --locked --target aarch64-unknown-linux-musl
)
built=driver/target/aarch64-unknown-linux-musl/release/keccak-driver
expected=5fcbb99970a9da565ebd9ef8e0ef29541b1618af9822af093777f43c8569cb65
actual=$(sha256sum "$built" | awk '{print $1}')
if [ "$actual" != "$expected" ]; then
  echo "keccak-driver ELF hash mismatch: expected $expected, got $actual" >&2
  exit 1
fi
cp "$built" bin/keccak-driver.elf
echo "OK: keccak-driver.elf ($actual)"
