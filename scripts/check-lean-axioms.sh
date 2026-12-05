#!/bin/sh
# Audit forbidden tokens, headline theorem axioms (via Lean.collectAxioms over an explicit
# theorem manifest), and executable spec/wrapper tests for a Lean workspace (lean or lean-hw)
# after build-all-lean.sh has built its modules.
set -eu
ws=${1:?usage: $0 lean|lean-hw}
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT

# Verify every expected headline theorem against the compiled environment using
# Lean.collectAxioms directly (no re-elaboration of audited source files and no
# string matching over diagnostic output).
verify_headline_axioms() {
  dir=$1
  manifest="scripts/lean-headline-theorems.txt"
  prog="$tmpdir/verify-$dir.lean"
  python3 -I - "$dir" "$manifest" "$prog" <<'PY'
import re, sys

ws, manifest_path, out_path = sys.argv[1], sys.argv[2], sys.argv[3]
name_re = re.compile(r"^[A-Za-z_][A-Za-z0-9_'.]*$")

imports = [
    "Lean.Util.CollectAxioms",
    "Lean.Elab.Command",
    "Slhdsa.Theorems",
    "Slhdsa.ApiTheorems",
    "Slhdsa.EncodingTheorems",
    "Slhdsa.Compat128",
    "Slhdsa.AdapterTheorems",
    "Ct.Theorems",
    "Ct.ShakeEncoding",
    "Ct.ShakeSets",
    "Ct.Sets.Sha2_128s",
    "Ct.Sets.Sha2_128f",
    "Ct.Sets.Sha2_192s",
    "Ct.Sets.Sha2_192f",
    "Ct.Sets.Sha2_256s",
    "Ct.Sets.Sha2_256f",
]
if ws == "lean-hw":
    imports += [
        "Slhdsa.Proofs.ChainTop",
        "Slhdsa.Proofs.CompressTop",
        "Slhdsa.Proofs.Compress512Top",
    ]

standard, constructive = [], []
with open(manifest_path, encoding="utf-8") as fh:
    for lineno, raw in enumerate(fh, 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) != 2 or parts[0] not in ("common", "hw", "hw-constructive") or not name_re.match(parts[1]):
            sys.exit(f"{manifest_path}:{lineno}: invalid entry: {raw.rstrip()}")
        scope, name = parts
        if scope == "common":
            standard.append(name)
        elif ws == "lean-hw" and scope == "hw":
            standard.append(name)
        elif ws == "lean-hw" and scope == "hw-constructive":
            constructive.append(name)

if not standard:
    sys.exit(f"{manifest_path}: no theorems loaded for {ws}")
if ws == "lean-hw" and not constructive:
    sys.exit(f"{manifest_path}: no hw-constructive theorems loaded for {ws}")

def fmt_list(names):
    return ", ".join(f"`{n}" for n in names)

lines = [f"import {m}" for m in imports]
lines += [
    "",
    "open Lean Elab Command in",
    "run_cmd do",
    "  let env ← getEnv",
    "  let check (allowed : List Name) (decls : Array Name) : CommandElabM Unit := do",
    "    for decl in decls do",
    "      match env.find? decl with",
    '      | none => throwError "missing expected headline declaration: {decl}"',
    "      | some (.thmInfo _) => pure ()",
    '      | some _ => throwError "expected theorem, found non-theorem declaration: {decl}"',
    "      for ax in (← Lean.collectAxioms decl) do",
    "        unless allowed.contains ax do",
    '          throwError "{decl} depends on unexpected axiom {ax}"',
]
for i in range(0, len(standard), 30):
    lines.append(f"  check [``propext, ``Classical.choice, ``Quot.sound] #[{fmt_list(standard[i:i+30])}]")
if constructive:
    lines.append(f"  check [``propext, ``Quot.sound] #[{fmt_list(constructive)}]")

with open(out_path, "w", encoding="utf-8") as out:
    out.write("\n".join(lines) + "\n")

print(f"{ws}: verifying {len(standard)} standard + {len(constructive)} constructive headline theorems")
PY
  rc=0
  out=$(cd "$dir" && lake env lean "$prog" 2>&1) || rc=$?
  if [ "$rc" -ne 0 ] || [ -n "$out" ]; then
    printf '%s\n' "$out" >&2
    echo "axiom verification FAILED for $dir (rc=$rc)" >&2
    exit 1
  fi
  echo "$dir: all headline theorems verified ok"
}

case "$ws" in
  lean)
    if ls lean/Slhdsa | grep -q External; then
      echo "FOUND opaque/external declarations in lean/Slhdsa" >&2; exit 1
    fi
    if grep -nE "^(axiom|opaque|noncomputable opaque)|sorry" lean/Slhdsa/Funs.lean lean/Slhdsa/Types.lean; then
      echo "FOUND an axiom or opaque declaration in the extraction" >&2; exit 1
    fi
    if grep -rnwE "sorry|admit|native_decide|bv_decide" lean/Slhdsa lean/Spec lean/Spec.lean lean/Slhdsa.lean \
       || grep -rnE "^[[:space:]]*(axiom|opaque) " lean/Slhdsa lean/Spec; then
      echo "FOUND sorry/axiom/native_decide/bv_decide in lean proofs" >&2; exit 1
    fi
    if grep -RnwE "sorry|admit|native_decide|bv_decide" lean/Ct lean/Ct.lean \
       || grep -RnE "^[[:space:]]*(axiom|opaque) " lean/Ct lean/Ct.lean; then
      echo "FOUND sorry/axiom/native_decide/bv_decide in lean/Ct proofs" >&2; exit 1
    fi

    verify_headline_axioms lean

    (cd lean && lake build spectest)
    tmp_vectors="$tmpdir/vectors.json"
    for invalid in '{}' '{"sigVer":[]}' '{"sigVer":[{},{}]}'; do
      printf '%s\n' "$invalid" > "$tmp_vectors"
      if (cd lean && .lake/build/bin/spectest 128f ver "$tmp_vectors") >/dev/null 2>&1; then
        echo "spec test accepted malformed vectors" >&2; exit 1
      fi
    done
    spec_pids=""
    for s in 128s 128f 192s 192f 256s 256f shake-128s shake-128f shake-192s shake-192f shake-256s shake-256f; do
      (cd lean && .lake/build/bin/spectest "$s" ver) &
      spec_pids="$spec_pids $!"
    done
    spec_fail=0
    for pid in $spec_pids; do wait "$pid" || spec_fail=1; done
    [ "$spec_fail" -eq 0 ] || { echo "spec test FAILED" >&2; exit 1; }
    ;;

  lean-hw)
    if grep -nE "^(axiom|opaque|noncomputable opaque)|sorry" lean-hw/Slhdsa/Funs.lean lean-hw/Slhdsa/Types.lean; then
      echo "FOUND an axiom or opaque declaration in the hw-sha2 extraction" >&2; exit 1
    fi
    hwsrc=$(find -L lean-hw/Slhdsa lean-hw/Slhdsa.lean lean-hw/ArmTest.lean -name '*.lean')
    # shellcheck disable=SC2086
    if grep -nwE "sorry|admit|native_decide|bv_decide" $hwsrc lean-hw/Arm.lean \
       || grep -nE "^[[:space:]]*(axiom|opaque) " $hwsrc \
       || grep -nE "^[[:space:]]*axiom " lean-hw/Arm.lean; then
      echo "FOUND sorry/axiom/native_decide/bv_decide in lean-hw proofs" >&2; exit 1
    fi
    if grep -RnwE "sorry|admit|native_decide|bv_decide" lean-hw/Ct lean-hw/Ct.lean \
       || grep -RnE "^[[:space:]]*(axiom|opaque) " lean-hw/Ct lean-hw/Ct.lean; then
      echo "FOUND sorry/axiom/native_decide/bv_decide in lean-hw/Ct proofs" >&2; exit 1
    fi

    verify_headline_axioms lean-hw

    (cd lean-hw && lake build Keccakasm.ReleaseWitness Slhdsa.Proofs.Hw.Wrappers Slhdsa.Proofs.Hw512.Wrappers \
      && lake env lean --run ArmTest.lean ../vectors/arm-wrappers.txt)
    ;;

  *)
    echo "usage: $0 lean|lean-hw" >&2
    exit 2
    ;;
esac
