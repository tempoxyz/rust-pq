#!/bin/sh
# Fetch the pinned Aeneas checkout under .tools/aeneas (with local patches under
# aeneas-patches/) for Lean-only builds (proofs.yml, security.yml), without
# building OCaml Charon/Aeneas binaries.
set -eu
cd "$(dirname "$0")/.."
repo_root=$(pwd)
rev=2e3d4488280bb8a95411db81019a7854a784861f
if [ ! -d .tools/aeneas/.git ]; then
  git clone --quiet https://github.com/AeneasVerif/aeneas.git .tools/aeneas
fi
cd .tools/aeneas
git fetch --quiet origin "$rev"
git checkout --quiet --force "$rev"
git apply "$repo_root/aeneas-patches/rust-pq-fixes.patch"
