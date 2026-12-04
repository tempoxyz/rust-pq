#!/bin/sh
# Build Aeneas and its pinned Charon under .tools/aeneas: upstream Aeneas at the
# audited commit recorded in RELEASE.md, plus aeneas-patches/rust-pq-fixes.patch
# (see aeneas-patches/README.md). Idempotent: an existing checkout keeps its
# build, and the patch is applied once.
#
# Needs git, opam (OCaml 5.3 is installed into the switch `aeneas-5.3`), rustup
# and GNU make (on macOS: brew install make).
set -eu
cd "$(dirname "$0")/.."
rev=2e3d4488280bb8a95411db81019a7854a784861f
patch="$(pwd)/aeneas-patches/rust-pq-fixes.patch"
if [ ! -d .tools/aeneas/.git ]; then
  git clone --quiet https://github.com/AeneasVerif/aeneas.git .tools/aeneas
fi
cd .tools/aeneas
if [ "$(git rev-parse HEAD)" != "$rev" ]; then
  git fetch --quiet origin "$rev"
  git checkout --quiet "$rev"
fi
# The patch also carries the regenerated builtin table
# (src/extract/ExtractBuiltinLean.ml), so building needs no Lean.
if git apply --reverse --check "$patch" 2>/dev/null; then
  echo "aeneas-patches/rust-pq-fixes.patch is already applied"
else
  git apply "$patch"
fi
[ -d "${OPAMROOT:-$HOME/.opam}" ] || opam init --bare --no-setup --yes --disable-sandboxing
opam switch list --short | grep -qx aeneas-5.3 || opam switch create aeneas-5.3 5.3.0 --yes
eval "$(opam env --switch=aeneas-5.3 --set-switch)"
opam install ./src --deps-only --yes
# Charon's OCaml bindings need it, and Aeneas's opam file does not list it.
opam install ppx_deriving_hash --yes
make=make
command -v gmake >/dev/null && make=gmake
$make setup-charon
$make
