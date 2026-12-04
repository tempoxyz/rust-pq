#!/bin/sh
# Build the Aeneas the extraction and proofs need, under .tools/aeneas: upstream
# Aeneas at the commit below, plus aeneas-patches/rust-pq-fixes.patch (see
# aeneas-patches/README.md), and the Charon that commit pins (charon-pin).
# Idempotent: rerunning it only rebuilds what changed.
#
# Needs git, opam (OCaml 5.3 goes into the switch `aeneas-5.3`), rustup, elan
# and GNU make (on macOS: brew install make).
set -eu
cd "$(dirname "$0")/.."
root=$(pwd)
rev=2e3d4488280bb8a95411db81019a7854a784861f
patch="$root/aeneas-patches/rust-pq-fixes.patch"

mkdir -p .tools
if [ ! -e .tools/aeneas ]; then
  git clone --quiet https://github.com/AeneasVerif/aeneas.git .tools/aeneas
fi
cd .tools/aeneas
if [ -d .git ]; then
  if [ "$(git rev-parse HEAD)" != "$rev" ]; then
    git fetch --quiet origin "$rev"
    git checkout --quiet "$rev"
  fi
  # Apply the patch once: skip when it is already in the tree.
  if git apply --reverse --check "$patch" 2>/dev/null; then
    echo "rust-pq-fixes.patch already applied"
  else
    git apply "$patch"
  fi
else
  echo "warning: .tools/aeneas is not a git checkout; using it as it is" >&2
fi

# The builtin table src/extract/ExtractBuiltinLean.ml is generated from the
# patched Lean library; regenerate it before building the extractor.
(cd backends/lean && lake exe cache get && lake build && lake exe extract)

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
echo "aeneas: $(pwd)/bin/aeneas"
echo "charon: $(charon/bin/charon version)"
