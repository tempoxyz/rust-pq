#!/bin/sh
# Build Aeneas and its pinned Charon under .tools/aeneas, at the audited commit
# recorded in RELEASE.md plus local patches under aeneas-patches/. Needs opam
# (OCaml 5.3 is installed into the switch `aeneas-5.3`), rustup and GNU make.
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
