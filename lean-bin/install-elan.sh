#!/usr/bin/env bash
# GitHub Actions bootstrap. Each Lake package pins its own Lean release.
set -euo pipefail
version=v4.5.0
arch=$(uname -m)
case "$arch" in
  x86_64)  digest=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4 ;;
  aarch64) digest=bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695 ;;
  *) echo "no elan pin for $arch" >&2; exit 1 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
curl -fsSL --retry 3 -o "$tmp/elan.tar.gz" \
  "https://github.com/leanprover/elan/releases/download/$version/elan-$arch-unknown-linux-gnu.tar.gz"
echo "$digest  $tmp/elan.tar.gz" | sha256sum -c
tar -xzf "$tmp/elan.tar.gz" -C "$tmp"
"$tmp/elan-init" -y --default-toolchain none --no-modify-path
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
