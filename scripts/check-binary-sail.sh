#!/usr/bin/env bash
# Regenerate the complete per-word inventory and its proofs out of tree.
# Optional REGEN=1 also runs Sail 0.20.3 on the pinned sail-arm sources.
set -euo pipefail
cd "$(dirname "$0")/.."
S=lean-bin/cross-check/sail
B=$S/bridge
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if [[ ${REGEN:-0} == 1 ]]; then "$S/sail/gen.sh" verify; fi
sed 's/THE_MODULE_NAME/Armv9Bridge/g' "$S/sail/BridgeExtras.lean" |
  cmp - "$S/gen/lean/Armv9Bridge/Armv9Bridge/BridgeExtras.lean"
python3 -I -B lean-bin/gen/portable.py --check
(cd "$B" && lake build Bridge.Words RpqBinary && lake env lean DumpDecode.lean > "$out/decoded")
python3 -I -B "$S/sail/gen_proofs.py" "$out/decoded" "$out/Bridge"
diff -ru "$B/Bridge/Proofs" "$out/Bridge/Proofs"
diff -u "$B/Bridge/Proofs.lean" "$out/Bridge/Proofs.lean"
diff -u "$B/Axioms.lean" "$out/Axioms.lean"
lean-bin/check-proof.sh sail
(cd "$B" && lake build difftest)
"$B/.lake/build/bin/difftest" "${STATES:-200}" "${SEED:-88172645463325252}"
"$B/.lake/build/bin/difftest" "${MUTANTS:-20}" 7 mutate
