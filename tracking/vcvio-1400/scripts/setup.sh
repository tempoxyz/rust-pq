#!/bin/sh
# Fetch the VCVio commit named in vcvio.rev into ../../.tools/VCVio-1400, with its Mathlib cache.
set -eu
cd "$(dirname "$0")/.."
rev=$(tr -d '[:space:]' < vcvio.rev)
v=../../.tools/VCVio-1400
if [ ! -d "$v/.git" ]; then
  git clone --quiet https://github.com/Verified-zkEVM/VCVio.git "$v"
fi
cd "$v"
git fetch --quiet origin "$rev"
git checkout --quiet "$rev"
lake exe cache get
