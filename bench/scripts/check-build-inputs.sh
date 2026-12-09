#!/usr/bin/env bash
# Checks how the bench crate resolves its build and run inputs.
#
#   empty-env   : an environment variable set to the empty string acts as unset, as with
#                 ${VAR:-default} in run.sh. OPENSSL_DIR="" compiles the OpenSSL harness against
#                 the directory run.sh logs, not "/include"; BENCH_SETS="" lists the same
#                 benchmarks as an unset BENCH_SETS (BENCH_ONLY is covered by tests/empty_env.rs).
#   c-inputs    : after a build, editing any one C source or header under c/ or vendor/slhdsa-c
#                 (subdirectories included) makes cargo rerun the build script and recompile the
#                 C archives instead of reusing them.
#
# Usage: scripts/check-build-inputs.sh (from anywhere). Exits non-zero on failure. Set
# OPENSSL_DIR to an OpenSSL >= 3.5 for the checks that build the crate; they are skipped otherwise.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.cargo/bin:$PATH"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
export CARGO_TARGET_DIR="$scratch/target"
fail=0

# empty-env, OPENSSL_DIR: the include directory the harness is compiled with, read from cargo's
# build log (the compile itself may fail when that directory holds no OpenSSL; only the flag matters).
expected="$(OPENSSL_DIR="" bash -c 'echo "${OPENSSL_DIR:-/opt/homebrew/opt/openssl@4}"')/include"
OPENSSL_DIR="" cargo build -vv --lib > "$scratch/empty.log" 2>&1
used=$(grep -o -E '"-I" "[^"]*/include"' "$scratch/empty.log" | head -1 | sed -E 's/"-I" "([^"]*)"/\1/')
if [ "$used" = "$expected" ]; then
  echo "ok: empty OPENSSL_DIR builds against $used, as run.sh logs"
else
  echo "FAIL: empty OPENSSL_DIR builds against '$used'; run.sh logs $expected"; fail=1
fi

if [ -z "${OPENSSL_DIR:-}" ]; then
  echo "skip: the checks below need OPENSSL_DIR set to an OpenSSL >= 3.5 to build"
  exit $fail
fi

# empty-env, BENCH_SETS: the benchmarks the sets bench registers, with the variable unset and empty.
(unset BENCH_SETS; cargo bench -q --bench sets -- --list) > "$scratch/sets-unset.txt" 2> "$scratch/sets-unset.log" \
  || { echo "FAIL: cargo bench --bench sets -- --list"; tail -20 "$scratch/sets-unset.log"; exit 1; }
BENCH_SETS="" cargo bench -q --bench sets -- --list > "$scratch/sets-empty.txt" 2> "$scratch/sets-empty.log" \
  || { echo "FAIL: BENCH_SETS= cargo bench --bench sets -- --list"; tail -20 "$scratch/sets-empty.log"; exit 1; }
n_unset=$(grep -c ': benchmark' "$scratch/sets-unset.txt")
if [ "$n_unset" -gt 0 ] && cmp -s "$scratch/sets-unset.txt" "$scratch/sets-empty.txt"; then
  echo "ok: empty BENCH_SETS lists the same $n_unset benchmarks as unset"
else
  echo "FAIL: empty BENCH_SETS lists $(grep -c ': benchmark' "$scratch/sets-empty.txt") benchmarks; unset lists $n_unset"; fail=1
fi

# c-inputs: touch each C source and header in turn and rebuild.
cargo build --lib > "$scratch/first.log" 2>&1 || { echo "FAIL: first build"; tail -20 "$scratch/first.log"; exit 1; }
checked=0
c_fail=0
while IFS= read -r f; do
  touch "$f"
  cargo build -vv --lib > "$scratch/again.log" 2>&1 || { echo "FAIL: build after editing $f"; tail -20 "$scratch/again.log"; exit 1; }
  checked=$((checked + 1))
  if grep -q -E '^ *Fresh slhdsa-bench' "$scratch/again.log" || ! grep -q 'slh_dsa.c' "$scratch/again.log"; then
    echo "FAIL: after editing $f cargo reused the compiled C archives"; c_fail=1
  fi
done < <(find c vendor/slhdsa-c -type f \( -name '*.c' -o -name '*.h' \) | sort)
if [ "$checked" -eq 0 ]; then
  echo "FAIL: found no C sources or headers"; fail=1
elif [ $c_fail -eq 0 ]; then
  echo "ok: editing any of the $checked C sources and headers recompiles the C archives"
else
  fail=1
fi
exit $fail
