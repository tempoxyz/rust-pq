#!/usr/bin/env bash
# Build pinned QEMU v9.0.4 linux-user binaries (qemu-x86_64 and qemu-aarch64)
# with AArch64 ID_AA64ISAR0 SHA2/SHA3 CPU properties (x-sha2, x-sha3) for
# dynamic ISA-tier dispatch testing under real SIGILL enforcement.
#
# QEMU v9.0.4 includes the upstream fix for linux-user/x86_64 open_self_maps
# crashes on Linux 6.x kernels (QEMU issue #2168) and requires only meson >= 0.63.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
QEMU_TAG="v9.0.4"
QEMU_COMMIT="a17976b04f2117e1bab64358f873b36fe4561520"
OUT_DIR="${1:-$REPO_ROOT/.tools/qemu-user}"
PATCH_DIR="$REPO_ROOT/scripts/qemu-patches"

if [ -x "$OUT_DIR/bin/qemu-x86_64" ] && [ -x "$OUT_DIR/bin/qemu-aarch64" ]; then
  echo "Using cached QEMU linux-user binaries in $OUT_DIR/bin"
  "$OUT_DIR/bin/qemu-x86_64" --version
  "$OUT_DIR/bin/qemu-aarch64" --version
  exit 0
fi

WORK_DIR="$(mktemp -d)"
trap 'rm -rf "$WORK_DIR"' EXIT

git clone --depth 1 --branch "$QEMU_TAG" https://github.com/qemu/qemu.git "$WORK_DIR/src"
ACTUAL_COMMIT="$(git -C "$WORK_DIR/src" rev-parse HEAD)"
if [ "$ACTUAL_COMMIT" != "$QEMU_COMMIT" ]; then
  echo "error: expected QEMU commit $QEMU_COMMIT, got $ACTUAL_COMMIT" >&2
  exit 1
fi

for p in "$PATCH_DIR"/[0-9][0-9][0-9][0-9]-*.patch; do
  [ -f "$p" ] || continue
  git -C "$WORK_DIR/src" apply "$p"
done

mkdir -p "$WORK_DIR/build"
cd "$WORK_DIR/build"
"$WORK_DIR/src/configure" \
  --target-list=x86_64-linux-user,aarch64-linux-user \
  --disable-system \
  --disable-docs \
  --disable-tools \
  --disable-guest-agent \
  --disable-slirp \
  --disable-capstone \
  --disable-fdt \
  --disable-werror

ninja -j"$(nproc)" qemu-x86_64 qemu-aarch64

mkdir -p "$OUT_DIR/bin"
install -m 0755 qemu-x86_64 qemu-aarch64 "$OUT_DIR/bin/"
"$OUT_DIR/bin/qemu-x86_64" --version
"$OUT_DIR/bin/qemu-aarch64" --version
