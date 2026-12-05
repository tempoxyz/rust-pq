#!/bin/sh
# Fetch the pinned VCVio checkout under .tools/VCVio-upstream (security/README.md).
set -eu
cd "$(dirname "$0")/.."
rev=a10530a59390442437f3c69db11015c4dd437839
if [ ! -d .tools/VCVio-upstream/.git ]; then
  git clone --quiet https://github.com/Verified-zkEVM/VCVio.git .tools/VCVio-upstream
fi
cd .tools/VCVio-upstream
git fetch --quiet origin "$rev"
git checkout --quiet "$rev"
