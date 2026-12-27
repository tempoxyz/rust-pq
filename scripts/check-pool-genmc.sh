#!/usr/bin/env bash
# Model-check rust/src/pool.rs under the Rust (C++20/RC11) memory model with
# Miri-GenMC (verus/pool/README.md, "GenMC").
#
#   MIRI_TOOLCHAIN=miri ./scripts/check-pool-genmc.sh [scenario...]
#
# MIRI_TOOLCHAIN must name a rustup toolchain with a Miri built with
# `./miri install --features=genmc` (the distributed nightly Miri has no
# GenMC). Every scenario must finish with no errors, and every ordering mutant
# must be rejected.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TOOLCHAIN="${MIRI_TOOLCHAIN:-miri}"
CRATE="$ROOT/verus/pool/genmc"
export MIRIFLAGS="-Zmiri-genmc -Zmiri-disable-stacked-borrows -Zmiri-ignore-leaks -Zmiri-genmc-verbose"
SCENARIOS=("$@")
if [[ ${#SCENARIOS[@]} -eq 0 ]]; then
    SCENARIOS=(smoke nested unwind panic park reuse spin contend)
fi
# Mutant index in build.rs -> scenario that must reject it.
MUTANTS=(0:smoke 1:smoke 2:smoke 3:smoke 4:contend 5:contend)
LOGS="$(mktemp -d)"
trap 'rm -rf "$LOGS"' EXIT

run() { # name mutant scenario
    local target="$LOGS/target-$2"
    POOL_GENMC_MUTANT="$2" CARGO_TARGET_DIR="$target" \
        cargo "+$TOOLCHAIN" miri run --manifest-path "$CRATE/Cargo.toml" --bin "$3" \
        >"$LOGS/$1.log" 2>&1 && echo ok >"$LOGS/$1.status" || echo fail >"$LOGS/$1.status"
}

# POOL_GENMC_MUTANT must be unset (not empty) for the real code.
run_real() {
    CARGO_TARGET_DIR="$CRATE/target" \
        cargo "+$TOOLCHAIN" miri run --manifest-path "$CRATE/Cargo.toml" --bin "$1" \
        >"$LOGS/$1.log" 2>&1 && echo ok >"$LOGS/$1.status" || echo fail >"$LOGS/$1.status"
}

for s in "${SCENARIOS[@]}"; do run_real "$s" & done
for m in "${MUTANTS[@]}"; do
    s="${m#*:}"
    if [[ " ${SCENARIOS[*]} " == *" $s "* ]]; then run "mutant-${m%%:*}" "${m%%:*}" "$s" & fi
done
wait

status=0
for s in "${SCENARIOS[@]}"; do
    # A scenario whose every execution blocked would pass vacuously.
    if [[ "$(cat "$LOGS/$s.status")" == ok ]] && grep -q 'No errors found' "$LOGS/$s.log" &&
        ! grep -qE 'complete executions explored: 0$' "$LOGS/$s.log"; then
        echo "$s: $(grep -h 'Verification complete' "$LOGS/$s.log")"
    else
        echo "$s: FAILED" >&2; tail -40 "$LOGS/$s.log" >&2; status=1
    fi
done
for m in "${MUTANTS[@]}"; do
    i="${m%%:*}"; s="${m#*:}"
    [[ -f "$LOGS/mutant-$i.status" ]] || continue
    if [[ "$(cat "$LOGS/mutant-$i.status")" == fail ]] && grep -q 'Undefined Behavior' "$LOGS/mutant-$i.log"; then
        echo "mutant $i on $s: rejected ($(grep -h -m1 'Undefined Behavior' "$LOGS/mutant-$i.log"))"
    else
        echo "mutant $i on $s: NOT rejected" >&2; tail -20 "$LOGS/mutant-$i.log" >&2; status=1
    fi
done
exit $status
