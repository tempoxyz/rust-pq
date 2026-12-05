#!/bin/sh
# Clone upstream Aeneas and apply the repo patch (Lean library only, no OCaml).
# Used by scripts/check.sh so Lean builds work without an OCaml/opam install.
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
if [ "$head_rev" = "$rev" ]; then
  tmp_patch=$(mktemp)
  trap 'rm -f "$tmp_patch"' EXIT
  norm_diff < "$patch" > "$tmp_patch"
  if [ -z "$(git ls-files --others --exclude-standard)" ] &&      git -c diff.noprefix=false -c diff.mnemonicPrefix=false diff --no-ext-diff | norm_diff | cmp -s - "$tmp_patch"; then
    exit 0
  elif [ -n "$(git status --porcelain)" ]; then
    if [ -z "${CI:-}" ] && [ "${FORCE_RESET:-0}" != "1" ]; then
      echo "error: .tools/aeneas has local modifications that differ from aeneas-patches/rust-pq-fixes.patch." >&2
      echo "Refresh the patch or re-run with FORCE_RESET=1 to reset .tools/aeneas." >&2
      exit 1
    fi
  fi
fi
git fetch --quiet origin "$rev"
git checkout --quiet --force "$rev"
git clean -fdq --exclude=.lake
git apply "$patch"
git ls-files --others --exclude-standard | while IFS= read -r f; do
  [ -n "$f" ] && git add -N -- "$f"
done
