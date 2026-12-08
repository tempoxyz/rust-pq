#!/usr/bin/env bash
# Deterministic Timecop (Valgrind Memcheck) CI runner for slhdsa & slhdsa-compat.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
CRATE="$ROOT/ct-evidence/ci-ct"
CARGO="${CARGO:-cargo}"
ARCH="$(uname -m)"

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
    if [ "$ARCH" = "aarch64" ]; then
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

check_vg_error_record() {
    local vg_log="$1" expected_diag="$2" require_origin="$3"
    shift 3
    python3 - "$vg_log" "$expected_diag" "$require_origin" "$@" <<'PY'
import re
import sys
from pathlib import Path

vg_log = Path(sys.argv[1]).read_text(errors="replace")
expected_diag = sys.argv[2]
require_origin = sys.argv[3] == "yes"
expected_frames = [f for f in sys.argv[4:] if f]

prefix_re = re.compile(r"^==\d+== ?")
frame_re = re.compile(r"^(at|by)\s+0x[0-9A-Fa-f]+:\s+(.*)$")

# Split Valgrind's own --log-file output into stanzas separated by blank ==PID== lines.
records: list[list[str]] = []
cur: list[str] = []
for raw in vg_log.splitlines():
    if not prefix_re.match(raw):
        continue
    body = prefix_re.sub("", raw, count=1).strip()
    if not body:
        if cur:
            records.append(cur)
            cur = []
    else:
        cur.append(body)
if cur:
    records.append(cur)

for rec in records:
    if not any(expected_diag in line for line in rec):
        continue
    # Match expected frames only in the fault backtrace (before any origin section).
    fault_lines: list[str] = []
    for line in rec:
        if "Uninitialised value was created by" in line:
            break
        fault_lines.append(line)
    frame_lines = [m.group(2) for line in fault_lines if (m := frame_re.match(line))]
    if not all(any(f in fl for fl in frame_lines) for f in expected_frames):
        continue
    if require_origin and not any(
        "Uninitialised value was created by a client request" in line for line in rec
    ):
        continue
    sys.exit(0)

sys.stderr.write(
    f"no single Valgrind error record matched diag={expected_diag!r}, "
    f"frames={expected_frames!r}, require_origin={require_origin}\n"
)
sys.exit(1)
PY
}

run_vg_expect_fail() {
    local label="$1" bin="$2" mode="$3" log="$4" expected_diag="$5" expected_frame="$6" require_origin="${7:-yes}" extra_frame="${8:-}" extra_frame2="${9:-}"
    local vg_log="${log%.log}.vg.log"
    set +e
    valgrind "${VG_ARGS[@]}" "--log-file=$vg_log" "$bin" "$mode" >"$log" 2>&1
    local rc=$?
    set -e
    if [ "$rc" -ne 42 ]; then
        echo "FAIL: [$label] expected Valgrind exit 42, got $rc" >&2
        emit_ci_error "$label" "expected Valgrind exit 42, got $rc" "$vg_log"
        cat "$log" >&2
        cat "$vg_log" >&2
        exit 1
    fi
    local check_origin="no"
    if [ "$require_origin" = "yes" ] && [ "$VG_TRACK_ORIGINS" = "yes" ]; then
        check_origin="yes"
    fi
    if ! check_vg_error_record "$vg_log" "$expected_diag" "$check_origin" "$expected_frame" "$extra_frame" "$extra_frame2"; then
        echo "FAIL: [$label] Valgrind error record did not match expected diagnostic/frames/origin" >&2
        emit_ci_error "$label" "Valgrind error record mismatch ($expected_diag @ $expected_frame)" "$vg_log"
        cat "$log" >&2
        cat "$vg_log" >&2
        exit 1
    fi
    echo "PASS: [$label] detected expected taint diagnostic at $expected_frame (exit 42)"
}

run_vg_expect_clean() {
    local label="$1" bin="$2" log="$3" required_backend="${4:-}"
    local vg_log="${log%.log}.vg.log"
    set +e
    valgrind "${VG_ARGS[@]}" "--log-file=$vg_log" "$bin" all >"$log" 2>&1
    local rc=$?
    set -e
    if [ "$rc" -ne 0 ]; then
        echo "FAIL: [$label] Valgrind exited with $rc" >&2
        emit_ci_error "$label" "Valgrind exited with $rc" "$vg_log"
        cat "$log" >&2
        cat "$vg_log" >&2
        exit 1
    fi
    if ! grep -q "ERROR SUMMARY: 0 errors from 0 contexts" "$vg_log"; then
        echo "FAIL: [$label] missing clean Valgrind error summary" >&2
        emit_ci_error "$label" "missing clean Valgrind error summary" "$vg_log"
        cat "$log" >&2
        cat "$vg_log" >&2
        exit 1
    fi
    if [ -n "$required_backend" ] && ! grep -Fq "$required_backend" "$log"; then
        echo "FAIL: [$label] required hardware backend did not run ($required_backend)" >&2
        emit_ci_error "$label" "required hardware backend did not run ($required_backend)" "$log"
        cat "$log" >&2
        cat "$vg_log" >&2
        exit 1
    fi
    if [[ "$label" == *"parallel"* ]] && ! grep -Eq "parallel_workers=([2-9]|[1-9][0-9]+)" "$log"; then
        echo "FAIL: [$label] parallel signing did not have >=2 available workers" >&2
        emit_ci_error "$label" "parallel signing fell back to serial (<2 workers)" "$log"
        cat "$log" >&2
        cat "$vg_log" >&2
        exit 1
    fi
    grep -E "^timecop: (mode=|hw-features|backend-check|note:)" "$log" || true
    echo "PASS: [$label] 0 errors from 0 contexts"
}

TMPDIR_TC="$(mktemp -d -t slhdsa-timecop-XXXXXX)"
trap 'rm -rf "$TMPDIR_TC"' EXIT

if [ "$ARCH" = "aarch64" ]; then
    VARIANTS=(default hw-sha2 platform-sha2 parallel)
else
    # hw-sha2 is an aarch64-only feature (no-op on x86_64); x86_64 hardware
    # backends are enabled under platform-sha2 and parallel.
    VARIANTS=(default platform-sha2 parallel)
fi

for variant in "${VARIANTS[@]}"; do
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
        run_vg_expect_fail \
            "positive-control-branch ($variant)" "$bin" control-branch "$TMPDIR_TC/control-branch.log" \
            "Conditional jump or move depends on uninitialised value" \
            "positive_control_branch" \
            "yes"
        run_vg_expect_fail \
            "positive-control-lookup ($variant)" "$bin" control-lookup "$TMPDIR_TC/control-lookup.log" \
            "Use of uninitialised value" \
            "positive_control_lookup" \
            "yes"
        run_vg_expect_fail \
            "declassification-control ($variant)" "$bin" declass "$TMPDIR_TC/declass.log" \
            "Conditional jump or move depends on uninitialised value" \
            "test_declassification_control" \
            "no" \
            "slh_sign_internal" \
            "fors_sign"
    fi
    req_backend=""
    if [ "$ARCH" = "aarch64" ] && [ "$variant" != "default" ]; then
        req_backend="arm_sha256_hw=true"
    elif [ "$ARCH" = "x86_64" ] && [ "$variant" != "default" ]; then
        req_backend="x86_avx2=true"
    fi
    run_vg_expect_clean "all ($variant)" "$bin" "$TMPDIR_TC/all-$variant.log" "$req_backend"
done

echo "=== All Timecop CI checks passed ==="
