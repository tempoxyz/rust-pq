#!/bin/sh
# Rebuild the pinned binary and check it matches the hash in KeccakBin/Code.lean.
set -eu
cd "$(dirname "$0")/driver"
RUSTFLAGS="-C linker=rust-lld -C target-feature=+crt-static" \
  cargo build --release --locked --target aarch64-unknown-linux-musl
elf=target/aarch64-unknown-linux-musl/release/keccak-driver
want=$(grep -o 'sha256 "[0-9a-f]*"' ../KeccakBin/Code.lean | cut -d'"' -f2)
got=$(shasum -a 256 "$elf" | cut -d' ' -f1)
[ "$got" = "$want" ] || { echo "hash mismatch: got $got, pinned $want"; exit 1; }
echo "ok: $elf matches the pinned hash"
