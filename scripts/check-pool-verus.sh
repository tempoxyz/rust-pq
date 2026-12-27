#!/usr/bin/env bash
# Check the Verus model of rust/src/pool.rs (verus/pool/README.md).
#
#   VERUS=/path/to/verus ./scripts/check-pool-verus.sh
#
# Needs a Verus release (tested with 0.2026.12.06.d8ac11a) and the Rust
# toolchain it asks for. Fails if pool.rs changed since the model was last
# compared with it, if the model or harness leaves the trusted shims file, or if
# Verus reports an error.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
VERUS="${VERUS:-verus}"
# sha256 of rust/src/pool.rs up to its test module, when model.rs was checked.
POOL_SHA256=fb6e6015789a5c0886b5ab07123ae3b8c25cd7a23a08faaba9b1ab4901e72ad1

actual="$(python3 - "$ROOT/rust/src/pool.rs" <<'EOF'
import hashlib, sys
src = open(sys.argv[1], encoding="utf-8").read()
head = src.split("\n#[cfg(test)]\nmod tests {", 1)
assert len(head) == 2, "pool.rs test module marker not found"
print(hashlib.sha256(head[0].encode()).hexdigest())
EOF
)"
if [[ "$actual" != "$POOL_SHA256" ]]; then
    echo "rust/src/pool.rs changed (sha256 $actual)." >&2
    echo "Update verus/pool/src/model.rs to match, then POOL_SHA256 in $0." >&2
    exit 1
fi

# Only shims.rs may contain trusted (external_body / assume / admit) code.
if grep -nE 'external_body|external_fn|assume|admit' \
    "$ROOT/verus/pool/src/lib.rs" "$ROOT/verus/pool/src/model.rs"; then
    echo "trusted code outside verus/pool/src/shims.rs" >&2
    exit 1
fi

cd "$ROOT/verus/pool"
out="$("$VERUS" src/lib.rs --crate-type=lib --triggers-mode silent 2>&1)" || {
    echo "$out" >&2
    exit 1
}
echo "$out"
grep -qE 'verification results:: [0-9]+ verified, 0 errors' <<<"$out"
