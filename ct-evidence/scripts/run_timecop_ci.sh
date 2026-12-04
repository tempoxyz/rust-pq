#!/usr/bin/env bash
# Deterministic Timecop (Valgrind Memcheck) CI runner for slhdsa & slhdsa-compat.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
CRATE="$ROOT/ct-evidence/ci-ct"
CARGO="${CARGO:-cargo}"

# Containers often inherit large NOFILE limits that break Valgrind fd tables.
if [ "$(ulimit -n)" -gt 65536 ] 2>/dev/null; then
    ulimit -n 65536
fi

run_vg_expect_fail() {
    local label="$1" bin="$2" mode="$3" log="$4"
    set +e
    valgrind --track-origins=yes --error-exitcode=42 "$bin" "$mode" >"$log" 2>&1
    local rc=$?
    set -e
    if [ "$rc" -ne 42 ]; then
        echo "FAIL: [$label] expected Valgrind exit 42, got $rc" >&2
        cat "$log" >&2
        exit 1
    fi
    echo "PASS: [$label] detected leak as expected (exit 42)"
}

run_vg_expect_clean() {
    local label="$1" bin="$2" log="$3"
    if ! valgrind --track-origins=yes --error-exitcode=42 "$bin" all >"$log" 2>&1; then
        echo "FAIL: [$label] Valgrind reported secret-dependent control flow or memory access" >&2
        cat "$log" >&2
        exit 1
    fi
    if ! grep -q "ERROR SUMMARY: 0 errors from 0 contexts" "$log"; then
        echo "FAIL: [$label] missing clean Valgrind error summary" >&2
        cat "$log" >&2
        exit 1
    fi
    echo "PASS: [$label] 0 errors from 0 contexts"
}

TMPDIR_TC="$(mktemp -d -t slhdsa-timecop-XXXXXX)"
trap 'rm -rf "$TMPDIR_TC"' EXIT

for variant in default hw-sha2 platform-sha2 parallel; do
    tdir="$TMPDIR_TC/target-$variant"
    if [ "$variant" = "default" ]; then
        feats="valgrind"
    else
        feats="valgrind,$variant"
    fi
    echo "=== Building timecop ($variant: features=$feats) ==="
    (cd "$CRATE" && "$CARGO" build --release --locked --features "$feats" --bin timecop --target-dir "$tdir")
    bin="$tdir/release/timecop"
    if [ "$variant" = "default" ]; then
        run_vg_expect_fail "positive-control ($variant)" "$bin" control "$TMPDIR_TC/control.log"
        run_vg_expect_fail "declassification-control ($variant)" "$bin" declass "$TMPDIR_TC/declass.log"
    fi
    run_vg_expect_clean "all ($variant)" "$bin" "$TMPDIR_TC/all-$variant.log"
done

echo "=== All Timecop CI checks passed ==="
