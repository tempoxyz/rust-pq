#!/bin/sh
# Run the fuzz targets of rust/fuzz on the `parallel` build, which the proofs do not translate:
#   claims      the functions of rust/src/claims.rs, which lean/Slhdsa/Claims.lean proves for
#               every input of the default build, on fuzzed inputs;
#   rustcrypto  keys, signatures and verdicts on altered signatures against RustCrypto's
#               slh-dsa, all twelve sets.
# Needs a nightly toolchain and cargo-fuzz.
#
#   FUZZ_SECONDS  how long each target runs (default 60).
set -eu
cd "$(dirname "$0")/../rust/fuzz"
for target in claims rustcrypto; do
  echo "fuzz $target"
  cargo +nightly fuzz run "$target" --fuzz-dir . -- \
    -max_total_time="${FUZZ_SECONDS:-60}" -rss_limit_mb=4000 2>&1 | tail -n 2
done
