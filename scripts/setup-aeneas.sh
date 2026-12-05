#!/bin/sh
# Build Aeneas and its pinned Charon under .tools/aeneas, at the audited commit
# recorded in RELEASE.md plus local patches under aeneas-patches/. Needs opam
# (OCaml 5.3 is installed into the switch `aeneas-5.3`), rustup and GNU make.
set -eu

cd "$(dirname "$0")/.."
repo_root=$(pwd)
rev=2e3d4488280bb8a95411db81019a7854a784861f
patch="$repo_root/aeneas-patches/rust-pq-fixes.patch"
if [ ! -d .tools/aeneas/.git ]; then
  git clone --quiet https://github.com/AeneasVerif/aeneas.git .tools/aeneas
fi
cd .tools/aeneas
norm_diff() {
  sed '/^index [0-9a-f][0-9a-f]*\.\.[0-9a-f][0-9a-f]*/d'
}
head_rev=$(git rev-parse HEAD 2>/dev/null || true)
need_apply=1
if [ "$head_rev" = "$rev" ]; then
  tmp_patch=$(mktemp)
  trap 'rm -f "$tmp_patch"' EXIT
  norm_diff < "$patch" > "$tmp_patch"
  if [ -z "$(git ls-files --others --exclude-standard)" ] && \
     git -c diff.noprefix=false -c diff.mnemonicPrefix=false diff --no-ext-diff | norm_diff | cmp -s - "$tmp_patch"; then
    need_apply=0
  elif [ -n "$(git status --porcelain)" ]; then
    if [ -z "${CI:-}" ] && [ "${FORCE_RESET:-0}" != "1" ]; then
      echo "error: .tools/aeneas has local modifications that differ from aeneas-patches/rust-pq-fixes.patch." >&2
      echo "Refresh the patch or re-run with FORCE_RESET=1 to reset .tools/aeneas." >&2
      exit 1
    fi
  fi
fi
if [ "$need_apply" = "1" ]; then
  git fetch --quiet origin "$rev"
  git checkout --quiet --force "$rev"
  git clean -fdq --exclude=.lake --exclude=charon
  git apply "$patch"
  git ls-files --others --exclude-standard | while IFS= read -r f; do
    [ -n "$f" ] && git add -N -- "$f"
  done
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
