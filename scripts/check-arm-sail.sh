#!/usr/bin/env bash
# Gate for tools/arch-cosim/sail: the hand-written AArch64 instruction models
# (Aeneas.Std.CoreArch.Raw.AArch64) are proved equal to the Lean translation of the official
# Arm Sail model. Checks, in order:
#   1. the generated Sail model is byte-identical to what gen/gen.sh produced (gen/SHA256SUMS),
#   2. no sorry/admit/native_decide/bv_decide/axiom/opaque/extern in the proof sources,
#   3. lake build of the proofs (kernel-checked),
#   4. #print axioms of every headline theorem is within {propext, Classical.choice, Quot.sound},
#   5. the same holds for every declaration in ArmSailProofs (scripts/axiom-sweep.sh).
# Needs .tools/aeneas (scripts/setup-aeneas-lean.sh) and elan.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
ws=tools/arch-cosim/sail
cd "$root/$ws"
export PATH="$HOME/.elan/bin:$PATH"
[ -d "$root/.tools/aeneas/backends/lean" ] || "$root/scripts/setup-aeneas-lean.sh"

sha256sum --quiet -c gen/SHA256SUMS

if grep -nE '\b(sorry|admit|native_decide|bv_decide|implemented_by|extern)\b|^\s*(axiom|opaque|unsafe)\b' \
    ArmSailProofs.lean ArmSailProofs/*.lean; then
  echo "forbidden token in ArmSailProofs" >&2; exit 1
fi

lake build ArmSailProofs

theorems=(bcax_eq sha512h_eq sha512h2_eq sha512su0_eq sha512su1_eq eor3_eq rax1_eq xar_eq sched0_eq sched1_eq sha256h_eq sha256h2_eq and_eq orr_eq bic_eq eor_eq add4s_eq add2d_eq)
out=$( { echo "import ArmSailProofs"; for t in "${theorems[@]}"; do echo "#print axioms ArmSailProofs.$t"; done; } |
  lake env lean --stdin 2>&1)
echo "$out"
n=$(grep -cE "^.ArmSailProofs\.[A-Za-z0-9_]+. (depends on axioms|does not depend on any axioms)" <<<"$out" || true)
bad=$(grep -E "depends on axioms" <<<"$out" | sed -E "s/.*\[(.*)\]/\1/" | tr "," "\n" | tr -d " " | grep -vxE "propext|Classical\.choice|Quot\.sound" || true)
if [ "$n" -ne "${#theorems[@]}" ] || [ -n "$bad" ] || grep -qE "sorryAx|error" <<<"$out"; then
  echo "axiom check failed: $n/${#theorems[@]} theorems reported; non-standard axioms: ${bad:-none}" >&2; exit 1
fi

"$root/scripts/axiom-sweep.sh" "$ws" .:ArmSailProofs
echo "check-arm-sail: ${#theorems[@]} AArch64 instruction models proved equal to Sail Arm semantics"
