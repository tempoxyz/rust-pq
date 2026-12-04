#!/bin/sh
# Audit forbidden tokens, headline #print axioms, and executable spec/wrapper tests
# for a Lean workspace (lean or lean-hw) after build-all-lean.sh has built its modules.
set -eu
ws=${1:?usage: $0 lean|lean-hw}
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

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

    for f in Theorems ApiTheorems EncodingTheorems Compat128 AdapterTheorems; do
      n=$(grep -c "^#print axioms" "lean/Slhdsa/$f.lean")
      out=$(cd lean && lake env lean "Slhdsa/$f.lean" 2>&1)
      good=$(echo "$out" | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" || true)
      if [ "$good" -ne "$n" ] || echo "$out" | grep -q "error"; then
        echo "$out" | grep -E "error|axioms" | head -20 >&2
        echo "axiom check FAILED for lean/Slhdsa/$f.lean ($good of $n)" >&2; exit 1
      fi
      echo "lean/Slhdsa/$f.lean: $n theorems ok"
    done

    for f in Theorems ShakeEncoding ShakeSets Sets/Sha2_128s Sets/Sha2_128f Sets/Sha2_192s Sets/Sha2_192f Sets/Sha2_256s Sets/Sha2_256f; do
      n=$(grep -c "^#print axioms" "lean/Ct/$f.lean")
      out=$(cd lean && lake env lean "Ct/$f.lean" 2>&1)
      good=$(echo "$out" | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" || true)
      if [ "$good" -ne "$n" ] || echo "$out" | grep -q "error"; then
        echo "$out" | grep -E "error|axioms" | head -20 >&2
        echo "axiom check FAILED for lean/Ct/$f.lean ($good of $n)" >&2; exit 1
      fi
      echo "lean/Ct/$f.lean: $n theorems ok"
    done

    (cd lean && lake build spectest)
    tmp_vectors=$(mktemp)
    trap 'rm -f "$tmp_vectors"' EXIT
    for invalid in '{}' '{"sigVer":[]}' '{"sigVer":[{},{}]}'; do
      printf '%s\n' "$invalid" > "$tmp_vectors"
      if (cd lean && .lake/build/bin/spectest 128f ver "$tmp_vectors") >/dev/null 2>&1; then
        echo "spec test accepted malformed vectors" >&2; exit 1
      fi
    done
    for s in 128s 128f 192s 192f 256s 256f shake-128s shake-128f shake-192s shake-192f shake-256s shake-256f; do
      (cd lean && .lake/build/bin/spectest "$s" ver)
    done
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

    for f in Theorems ApiTheorems EncodingTheorems Compat128 AdapterTheorems; do
      n=$(grep -c "^#print axioms" "lean-hw/Slhdsa/$f.lean")
      out=$(cd lean-hw && lake env lean "Slhdsa/$f.lean" 2>&1)
      good=$(echo "$out" | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" || true)
      if [ "$good" -ne "$n" ] || echo "$out" | grep -q "error"; then
        echo "$out" | grep -E "error|axioms" | head -20 >&2
        echo "axiom check FAILED for lean-hw/Slhdsa/$f.lean ($good of $n)" >&2; exit 1
      fi
      echo "lean-hw/Slhdsa/$f.lean: $n theorems ok"
    done

    hwthms="slhdsa.chain_blocks_spec slhdsa.compress_spec slhdsa.hw_chain_all_spec
      slhdsa.hw_compress_block_spec slhdsa.compress_block_undef slhdsa.chain_all_undef
      slhdsa.compress_block_no_spec slhdsa.chain_all_no_spec
      slhdsa.S512.compress_spec slhdsa.hw_compress512_spec slhdsa.hw_compress_block512_spec
      slhdsa.compress_block512_undef slhdsa.compress_block512_no_spec"
    n=0
    prog="import Slhdsa.Proofs.ChainTop
import Slhdsa.Proofs.CompressTop
import Slhdsa.Proofs.Compress512Top"
    for t in $hwthms; do
      n=$((n + 1))
      prog="$prog
#print axioms $t"
    done
    out=$(cd lean-hw && printf '%s\n' "$prog" | lake env lean --stdin 2>&1)
    good=$(echo "$out" | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" || true)
    if [ "$good" -ne "$n" ] || echo "$out" | grep -q "error"; then
      echo "$out" | head -20 >&2
      echo "hw-sha2 axiom check FAILED for kernel/guard theorems ($good of $n)" >&2; exit 1
    fi
    echo "lean-hw kernel and guard theorems: $n ok"

    out=$(cd lean-hw && printf 'import Slhdsa.Proofs.Compress512Top\n#print axioms slhdsa.sha256_hw_active_eq\n#print axioms slhdsa.sha512_hw_active_eq\n' | lake env lean --stdin 2>&1)
    [ "$(echo "$out" | grep -c "depends on axioms: \[propext, Quot.sound\]$")" -eq 2 ] || { echo "$out" >&2; echo "hw_active check FAILED" >&2; exit 1; }
    echo "lean-hw hw_active theorems: 2 ok"

    for f in Theorems ShakeEncoding ShakeSets Sets/Sha2_128s Sets/Sha2_128f Sets/Sha2_192s Sets/Sha2_192f Sets/Sha2_256s Sets/Sha2_256f; do
      n=$(grep -c "^#print axioms" "lean-hw/Ct/$f.lean")
      out=$(cd lean-hw && lake env lean "Ct/$f.lean" 2>&1)
      good=$(echo "$out" | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" || true)
      if [ "$good" -ne "$n" ] || echo "$out" | grep -q "error"; then
        echo "$out" | grep -E "error|axioms" | head -20 >&2
        echo "axiom check FAILED for lean-hw/Ct/$f.lean ($good of $n)" >&2; exit 1
      fi
      echo "lean-hw/Ct/$f.lean: $n theorems ok"
    done

    (cd lean-hw && lake build Keccakasm.ReleaseWitness Slhdsa.Proofs.Hw.Wrappers Slhdsa.Proofs.Hw512.Wrappers \
      && lake env lean --run ArmTest.lean ../vectors/arm-wrappers.txt)
    ;;

  *)
    echo "usage: $0 lean|lean-hw" >&2
    exit 2
    ;;
esac
