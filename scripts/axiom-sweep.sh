#!/usr/bin/env bash
# Axiom sweep: every declaration of the listed libraries of a Lean workspace may depend only on
# propext, Classical.choice and Quot.sound. Imports every module of those libraries (so
# declarations outside the headline files are covered too), collects the axioms of each
# declaration with Lean's own transitive collector, and fails on any other axiom.
# This uses the same dependency information as #print axioms, including shared dependencies.
# usage: scripts/axiom-sweep.sh <workspace-dir> <srcDir:Lib> [<srcDir:Lib> ...]
#   e.g. scripts/axiom-sweep.sh security .:Link .:Reduction ../lean:Spec ../lean:Slhdsa
set -euo pipefail
ws=${1:?usage: $0 <workspace> <srcDir:Lib>...}; shift
cd "$(dirname "$0")/../$ws"
export PATH="$HOME/.elan/bin:$PATH"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
roots=()
{
  echo "import Lean"
  for spec in "$@"; do
    src=${spec%%:*}; lib=${spec##*:}
    roots+=("$lib")
    { [ -f "$src/$lib.lean" ] && echo "$src/$lib.lean"; find "$src/$lib" -name '*.lean' 2>/dev/null; } |
      sed -e "s|^$src/||" -e 's|\.lean$||' -e 's|/|.|g' | sort -u | sed 's/^/import /'
  done
} > "$out/Sweep.lean"
modules=$(grep '^import ' "$out/Sweep.lean" | grep -cvx 'import Lean')
# shellcheck disable=SC2046
lake build $(grep '^import ' "$out/Sweep.lean" | grep -vx 'import Lean' | sed 's/^import //') > "$out/build.log" 2>&1 ||
  { grep -E -A20 '^error' "$out/build.log" | head -100; exit 1; }
cat >> "$out/Sweep.lean" <<EOL

open Lean Elab Command in
run_cmd liftCoreM do
  let env := (← getEnv).setExporting false
  let roots : List Name := [$(printf '`%s, ' "${roots[@]}" | sed 's/, $//')]
  let ours (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => roots.any (·.isPrefixOf env.header.moduleNames[idx]!)
    | none => false
  let names := env.constants.map₁.fold (init := #[]) fun acc n _ => if ours n then acc.push n else acc
  let standard : List Name := [\`propext, \`Classical.choice, \`Quot.sound]
  if names.isEmpty then throwError "axiom sweep: no declarations"
  -- Use the kernel environment through Lean’s standard per-module collector.
  let mut bad : Array (Name × Array Name) := #[]
  for n in names do
    let extra := (← collectAxioms n).filter (· ∉ standard)
    unless extra.isEmpty do bad := bad.push (n, extra)
  IO.println s!"axiom sweep: {names.size} declarations in $modules modules"
  unless bad.isEmpty do
    for (n, axs) in bad[:50] do IO.println s!"  {n}: {axs}"
    throwError "axiom sweep: {bad.size} declarations depend on non-standard axioms"
  IO.println "axiom sweep: ok"
EOL
cp "$out/Sweep.lean" "${SWEEP_KEEP:-/dev/null}" 2>/dev/null || true
LEAN_ABORT_ON_PANIC=1 lake env lean "$out/Sweep.lean"
