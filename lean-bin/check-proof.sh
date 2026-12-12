#!/usr/bin/env bash
# Every package runs exactly the same source and declaration checks. The
# independent toolchains cannot import one another's oleans.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:?usage: check-proof.sh primary|rpq|sail}" in
  primary)
    ws=lean-bin
    roots=(.:KeccakBin .:Harness .:Cosim)
    headlines=Audit.lean
    ;;
  rpq)
    ws=lean-bin/cross-check
    roots=(.:RpqBinary)
    headlines=Audit.lean
    ;;
  sail)
    ws=lean-bin/cross-check/sail/bridge
    roots=(.:Bridge ../gen/lean/Armv9Bridge:Armv9Bridge ../deps/lean-sail:Sail)
    headlines=Axioms.lean
    ;;
  *) exit 2 ;;
esac

# Include the generated Sail slice, its prelude, and the vendored Lean
# runtime. No exceptions for comments, generated modules, or private lemmas.
scripts/kernel-bypass-ban.sh lean-bin lean/Spec/Sha256.lean
if grep -rnwE --include='*.lean' --exclude-dir=.lake \
     'sorry|admit|axiom|opaque|native_decide|bv_decide|skipKernelTC|ofReduceBool|ofReduceNat|addDeclWithoutChecking|addDeclCore|implemented_by|unsafe' \
     lean-bin lean/Spec/Sha256.lean; then
  echo "forbidden Lean construct" >&2; exit 1
else
  status=$?
  if [[ $status != 1 ]]; then exit "$status"; fi
fi
scripts/axiom-sweep.sh "$ws" "${roots[@]}"

# Retain the named API checks as well as the all-declaration sweep. Missing
# results, extra output, and any non-standard dependency fail closed.
out=$(mktemp)
trap 'rm -f "$out"' EXIT
(cd "$ws" && LEAN_ABORT_ON_PANIC=1 lake env lean "$headlines") > "$out" || { cat "$out"; exit 1; }
python3 -I - "$ws/$headlines" "$out" <<'PY'
from pathlib import Path
import re
import sys

expected = re.findall(r'^#print axioms (\S+)$', Path(sys.argv[1]).read_text(), re.M)
lines = Path(sys.argv[2]).read_text().splitlines()
if not expected or len(expected) != len(set(expected)) or len(lines) != len(expected):
    sys.exit(f"expected distinct names for every result: {len(expected)} vs {len(lines)}")
for name, line in zip(expected, lines):
    m = re.fullmatch(r"'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
    if not m or m[1] != name or (m[2] and set(m[2].split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}):
        sys.exit(f"unexpected result for {name}: {line}")
print(f"ok: {len(expected)} headline theorems, standard axioms only")
PY
