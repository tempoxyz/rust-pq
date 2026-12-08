#!/usr/bin/env bash
# Run pre-built rust and compat release test binaries across restricted QEMU
# -cpu ISA tiers without Cargo lock contention.
set -euo pipefail

ARCH="${1:?usage: run-isa-tiers.sh <x86_64|aarch64> [qemu_bin_dir]}"
REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
QEMU_DIR="${2:-$REPO_ROOT/.tools/qemu-user/bin}"

RUST_TESTS=(isa_tier_dispatch compress shake256 hardening feature_composition parallel_engine)
COMPAT_TESTS=(base_api)

collect_bins() {
  local crate_dir="$1"
  shift
  local wanted="$1"
  shift
  local json_out
  json_out="$(mktemp)"
  (
    cd "$REPO_ROOT/$crate_dir"
    cargo test --locked --release "$@" --no-run --message-format=json
  ) >"$json_out"
  python3 -c '
import json, sys
wanted = sys.argv[1].split()
found = {}
with open(sys.argv[2], "r", encoding="utf-8") as f:
    for line in f:
        if not line.startswith("{"):
            continue
        msg = json.loads(line)
        if msg.get("reason") != "compiler-artifact":
            continue
        name = msg.get("target", {}).get("name")
        exe = msg.get("executable")
        if name in wanted and exe:
            found[name] = exe
missing = [w for w in wanted if w not in found]
if missing:
    sys.exit(f"missing compiled test binaries: {missing}")
for name in wanted:
    print(found[name])
' "$wanted" "$json_out"
  rm -f "$json_out"
}

if [ "$ARCH" = "x86_64" ]; then
  QEMU="$QEMU_DIR/qemu-x86_64"
  rust_bins_out="$(collect_bins rust "${RUST_TESTS[*]}" --features parallel)"
  mapfile -t RUST_BINS <<< "$rust_bins_out"
  compat_bins_out="$(collect_bins compat "${COMPAT_TESTS[*]}" --features platform-sha2)"
  mapfile -t COMPAT_BINS <<< "$compat_bins_out"
  TIERS=(
    "portable|qemu64"
    "sse41|qemu64,+ssse3,+sse4.1"
    "bmi2|qemu64,+ssse3,+sse4.1,+bmi1,+bmi2"
    "sha-ni|qemu64,+ssse3,+sse4.1,+sha-ni"
    "avx2|qemu64,+ssse3,+sse4.1,+xsave,+avx,+avx2"
    "avx2-bmi2|qemu64,+ssse3,+sse4.1,+xsave,+avx,+avx2,+bmi1,+bmi2"
    "avx2-bmi2-shani|qemu64,+ssse3,+sse4.1,+xsave,+avx,+avx2,+bmi1,+bmi2,+sha-ni"
    "native-avx512|native"
  )
  MAX_JOBS="${ISA_TIER_JOBS:-$(( $(nproc) >= 16 ? 4 : ($(nproc) >= 8 ? 2 : 1) ))}"
elif [ "$ARCH" = "aarch64" ]; then
  QEMU="$QEMU_DIR/qemu-aarch64"
  export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER="${CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER:-aarch64-linux-gnu-gcc}"
  # Work around upstream cpufeatures 0.3.1 (src/aarch64.rs) testing
  # `(hwcaps & (HWCAP_SHA3 | HWCAP_SHA512)) != 0` instead of `==`, which causes
  # dev-dependency `keccak 0.2.2` (reference test oracles only; not used by
  # slhdsa or slhdsa-compat) to execute FEAT_SHA3 instructions on
  # sha256-sha512-no-sha3.
  export RUSTFLAGS="${RUSTFLAGS:+$RUSTFLAGS }--cfg keccak_backend=\"soft\""
  rust_bins_out="$(collect_bins rust "${RUST_TESTS[*]}" --target aarch64-unknown-linux-gnu --features parallel)"
  mapfile -t RUST_BINS <<< "$rust_bins_out"
  compat_bins_out="$(collect_bins compat "${COMPAT_TESTS[*]}" --target aarch64-unknown-linux-gnu --features platform-sha2)"
  mapfile -t COMPAT_BINS <<< "$compat_bins_out"
  # Valid AArch64 ISA tiers per Rust's AArch64 target-feature model: `sha2`
  # checks FEAT_SHA1 + FEAT_SHA256, and `sha3` implies `sha2` and checks
  # FEAT_SHA512 + FEAT_SHA3 (so FEAT_SHA3 without FEAT_SHA512 is not a valid
  # target-feature combination).
  # See:
  #   https://doc.rust-lang.org/stable/reference/attributes/codegen.html#aarch64
  #   https://doc.rust-lang.org/stable/std/arch/macro.is_aarch64_feature_detected.html
  TIERS=(
    "neon-only|max,x-sha2=0,x-sha3=off"
    "sha256-only|max,x-sha2=1,x-sha3=off"
    "sha256-sha512-no-sha3|max,x-sha2=2,x-sha3=off"
    "max|max"
  )
  MAX_JOBS="${ISA_TIER_JOBS:-$(( $(nproc) >= 16 ? 4 : ($(nproc) >= 8 ? 2 : 1) ))}"
else
  echo "error: unsupported arch '$ARCH' (expected x86_64 or aarch64)" >&2
  exit 2
fi

if [ "${#RUST_BINS[@]}" -eq 0 ] || [ "${#COMPAT_BINS[@]}" -eq 0 ]; then
  echo "error: no test binaries collected" >&2
  exit 1
fi

run_tier() {
  local tier="$1"
  local cpu="$2"
  local log="/tmp/isa-tier-${ARCH}-${tier}.log"
  local t0 t1 bin_rc rc=0 failed_bin=""
  t0=$(date +%s)
  {
    echo "=== ${ARCH} tier: ${tier} (cpu=${cpu}) ==="
    for bin in "${RUST_BINS[@]}" "${COMPAT_BINS[@]}"; do
      echo "--- $(basename "$bin") ---"
      bin_rc=0
      if [ "$cpu" = "native" ]; then
        SLHDSA_EXPECT_ISA_TIER="$tier" "$bin" || bin_rc=$?
      elif [ "$ARCH" = "x86_64" ]; then
        SLHDSA_EXPECT_ISA_TIER="$tier" "$QEMU" -cpu "$cpu" "$bin" --test-threads=2 || bin_rc=$?
      else
        SLHDSA_EXPECT_ISA_TIER="$tier" "$QEMU" -L /usr/aarch64-linux-gnu -cpu "$cpu" "$bin" --test-threads=2 || bin_rc=$?
      fi
      if [ "$bin_rc" -ne 0 ]; then
        echo "BIN FAILED: $(basename "$bin") exit=${bin_rc}"
        rc="$bin_rc"
        failed_bin="$(basename "$bin")"
        break
      fi
    done
  } >"$log" 2>&1
  if [ "$rc" -ne 0 ]; then
    t1=$(date +%s)
    echo "FAILED ${ARCH} tier: ${tier} (cpu=${cpu}, bin=${failed_bin}, exit=${rc}) after $((t1-t0))s" >&2
    if [ "${GITHUB_ACTIONS:-}" = "true" ]; then
      echo "::error title=ISA tier ${ARCH}/${tier} failed::cpu=${cpu} bin=${failed_bin} exit=${rc}"
    fi
    tail -n 60 "$log" >&2
    return "$rc"
  fi
  t1=$(date +%s)
  echo "PASSED ${ARCH} tier: ${tier} (cpu=${cpu}) in $((t1-t0))s"
}

failed=0
pids=()
for entry in "${TIERS[@]}"; do
  IFS='|' read -r tier cpu <<< "$entry"
  run_tier "$tier" "$cpu" &
  pids+=($!)
  if [ "${#pids[@]}" -ge "$MAX_JOBS" ]; then
    for pid in "${pids[@]}"; do
      if ! wait "$pid"; then
        failed=1
      fi
    done
    pids=()
  fi
done
for pid in "${pids[@]}"; do
  if ! wait "$pid"; then
    failed=1
  fi
done
exit "$failed"
