#!/usr/bin/env bash
# Trust pipeline for one Lean project. Fails closed: any step that errors stops the run non-zero.
#
#   trust/ci.sh [OUT_DIR]
#
# Environment: PROJECT (default minirust-lean), REPO (default: parent of this directory),
# LEAN_BIN (directory with lean, lake, leanexport and the replay checkers).
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="${REPO:-$(dirname "$HERE")}"
PROJECT="${PROJECT:-minirust-lean}"
OUT="${1:-$HERE/out}"
LEAN_BIN="${LEAN_BIN:-$(dirname "$(command -v lean)")}"
export PATH="$LEAN_BIN:$PATH"
mkdir -p "$OUT"
CFG="$HERE/config/$PROJECT.json"
POLICY="$HERE/config/$PROJECT.preflight.json"
GOLDEN="$HERE/golden/$PROJECT.json"
TRANSLATOR="${TRANSLATOR_DIR:-}"
[ -z "$TRANSLATOR" ] && [ -d "$REPO/generator" ] && TRANSLATOR=generator
WITNESS_TARGET="${WITNESS_TARGET:-SpecWitness}"

step() { printf '\n== %s\n' "$*"; }

step "toolchain matches the reviewed lock"
python3 "$HERE/receipt.py" toolchain-check --lock "$HERE/config/toolchain-lock.json" --toolchain-bin "$LEAN_BIN"

step "preflight (before any elaboration)"
python3 "$HERE/preflight.py" "$POLICY" --repo "$REPO" --out "$OUT/preflight.json"

step "build project and satisfiability witnesses"
SB="$HERE/sandbox.sh"
(cd "$REPO" && "$SB" --rw "$REPO/.lake" -- lake build)
(cd "$REPO" && "$SB" --rw "$REPO/.lake" -- lake build "$WITNESS_TARGET")
# every module speclock loads, so no stale .olean outside the default targets is read
mapfile -t MODS < <(python3 -c 'import json,sys; print("\n".join(json.load(open(sys.argv[1]))["imports"]))' "$CFG")
(cd "$REPO" && "$SB" --rw "$REPO/.lake" -- lake build "${MODS[@]}")

step "build speclock"
(cd "$HERE" && "$SB" --rw "$HERE/.lake" -- lake build speclock)

step "spec-surface check against $GOLDEN"
python3 "$HERE/speclock.py" check "$CFG" "$GOLDEN" --repo "$REPO" --keep "$OUT/spec-surface.json" --report "$OUT/speclock-check.json"

step "kernel replay"
python3 "$HERE/replay.py" --golden "$GOLDEN" --repo "$REPO" --toolchain-bin "$LEAN_BIN" --out "$OUT/replay.json"

step "receipt"
python3 "$HERE/receipt.py" write --project "$PROJECT" --repo "$REPO" --golden "$GOLDEN" \
  --preflight "$OUT/preflight.json" --policy "$POLICY" --replay "$OUT/replay.json" --speclock-check "$OUT/speclock-check.json" \
  ${TRANSLATOR:+--translator-dir "$TRANSLATOR"} --toolchain-bin "$LEAN_BIN" --out "$OUT/receipt.json"
python3 "$HERE/receipt.py" verify "$OUT/receipt.json" --repo "$REPO" --golden "$GOLDEN" --toolchain-bin "$LEAN_BIN" --reports "$OUT"
echo "trust pipeline passed: $OUT/receipt.json"
