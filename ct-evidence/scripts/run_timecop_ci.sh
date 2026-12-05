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

# On aarch64, Memcheck --track-origins=yes triggers Valgrind's genSpill_ARM64
# offsetB < 4096 assertion (KDE bug 490182) on high-register-pressure 4-lane
# NEON/SHA-256 kernels. Disabling origin tracking preserves full V-bit taint
# detection (verified by the control runs below) without hitting the VEX spill
# limit.
if [ -z "${VG_TRACK_ORIGINS:-}" ]; then
    if [ "$(uname -m)" = "aarch64" ]; then
        VG_TRACK_ORIGINS="no"
    else
        VG_TRACK_ORIGINS="yes"
    fi
fi
VG_ARGS=("--track-origins=$VG_TRACK_ORIGINS" "--error-exitcode=42")

emit_ci_error() {
    local label="$1" reason="$2" log="$3"
    local excerpt
    excerpt="$({ grep -E 'vex:|impossible|Assertion|valgrind:|panicked|Process terminating|disInstr|unhandled instruction|SIGILL|SIGSEGV|Conditional jump|Use of uninitialised|Invalid read|Invalid write|ERROR SUMMARY|==[0-9]+==[[:space:]]+at |timecop:' "$log" || true; } | head -n 10 | tr '\n' ' ' | sed 's/  */ /g')"
    if [ -z "$excerpt" ]; then
        excerpt="$({ tail -n 10 "$log" || true; } | tr '\n' ' ' | sed 's/  */ /g')"
    fi
    echo "::error title=Timecop failure [$label]::$reason | $excerpt"
}

run_vg_expect_fail() {
    local label="$1" bin="$2" mode="$3" log="$4"
    set +e
    valgrind "${VG_ARGS[@]}" "$bin" "$mode" >"$log" 2>&1
    local rc=$?
    set -e
    if [ "$rc" -ne 42 ]; then
        echo "FAIL: [$label] expected Valgrind exit 42, got $rc" >&2
        emit_ci_error "$label" "expected Valgrind exit 42, got $rc" "$log"
        cat "$log" >&2
        exit 1
    fi
    if ! grep -q "Conditional jump or move depends on uninitialised value" "$log"; then
        echo "FAIL: [$label] exited 42 without expected uninitialised-value branch diagnostic" >&2
        emit_ci_error "$label" "exited 42 without expected uninitialised-value branch diagnostic" "$log"
        cat "$log" >&2
        exit 1
    fi
    echo "PASS: [$label] detected tainted branch as expected (exit 42)"
}

run_vg_expect_clean() {
    local label="$1" bin="$2" log="$3"
    set +e
    valgrind "${VG_ARGS[@]}" "$bin" all >"$log" 2>&1
    local rc=$?
    set -e
    if [ "$rc" -ne 0 ]; then
        echo "FAIL: [$label] Valgrind exited with $rc" >&2
        emit_ci_error "$label" "Valgrind exited with $rc" "$log"
        cat "$log" >&2
        exit 1
    fi
    if ! grep -q "ERROR SUMMARY: 0 errors from 0 contexts" "$log"; then
        echo "FAIL: [$label] missing clean Valgrind error summary" >&2
        emit_ci_error "$label" "missing clean Valgrind error summary" "$log"
        cat "$log" >&2
        exit 1
    fi
    grep -E "^timecop: (mode=|hw-features|note:)" "$log" || true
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
