#!/bin/sh
# Audit forbidden tokens, headline #print axioms, and executable spec/wrapper tests
# for a Lean workspace (lean or lean-hw) after build-all-lean.sh has built its modules.
set -eu
ws=${1:?usage: $0 lean|lean-hw}
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

max_jobs=8
if command -v nproc >/dev/null 2>&1; then
  ncpu=$(nproc)
  if [ "$ncpu" -lt "$max_jobs" ]; then
    max_jobs=$ncpu
  fi
fi

tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT

# Check `#print axioms` lines in a list of Lean files in parallel (read-only over built oleans).
check_axiom_files() {
  dir=$1
  shift
  active=0
  pids=""
  idx=0
  for rel in "$@"; do
    idx=$((idx + 1))
    log="$tmpdir/ax-$idx.log"
    (
      n=$(grep -c '^#print axioms' "$dir/$rel")
      rc=0
      out=$(cd "$dir" && lake env lean "$rel" 2>&1) || rc=$?
      good=$(printf '%s\n' "$out" | grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' || true)
      if [ "$rc" -ne 0 ] || [ "$good" -ne "$n" ] || printf '%s\n' "$out" | grep -q 'error'; then
        printf '%s\n' "$out" | grep -E 'error|axioms' | head -20 > "$log"
        printf 'axiom check FAILED for %s/%s (%s of %s, rc=%s)\n' "$dir" "$rel" "$good" "$n" "$rc" >> "$log"
        exit 1
      fi
      printf '%s/%s: %s theorems ok\n' "$dir" "$rel" "$n" > "$log"
    ) &
    pids="$pids $!:$log"
    active=$((active + 1))
    if [ "$active" -ge "$max_jobs" ]; then
      fail_batch=0
      for entry in $pids; do
        pid=${entry%%:*}
        log=${entry#*:}
        if ! wait "$pid"; then
          [ -f "$log" ] && cat "$log" >&2
          fail_batch=1
        else
          [ -f "$log" ] && cat "$log"
        fi
      done
      [ "$fail_batch" -eq 0 ] || exit 1
      pids=""
      active=0
    fi
  done
  fail_batch=0
  for entry in $pids; do
    pid=${entry%%:*}
    log=${entry#*:}
    if ! wait "$pid"; then
      [ -f "$log" ] && cat "$log" >&2
      fail_batch=1
    else
      [ -f "$log" ] && cat "$log"
    fi
  done
  [ "$fail_batch" -eq 0 ] || exit 1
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

    check_axiom_files lean \
      Slhdsa/Theorems.lean Slhdsa/ApiTheorems.lean Slhdsa/EncodingTheorems.lean Slhdsa/Compat128.lean Slhdsa/AdapterTheorems.lean \
      Ct/Theorems.lean Ct/ShakeEncoding.lean Ct/ShakeSets.lean \
      Ct/Sets/Sha2_128s.lean Ct/Sets/Sha2_128f.lean Ct/Sets/Sha2_192s.lean Ct/Sets/Sha2_192f.lean Ct/Sets/Sha2_256s.lean Ct/Sets/Sha2_256f.lean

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

    check_axiom_files lean-hw \
      Slhdsa/Theorems.lean Slhdsa/ApiTheorems.lean Slhdsa/EncodingTheorems.lean Slhdsa/Compat128.lean Slhdsa/AdapterTheorems.lean \
      Ct/Theorems.lean Ct/ShakeEncoding.lean Ct/ShakeSets.lean \
      Ct/Sets/Sha2_128s.lean Ct/Sets/Sha2_128f.lean Ct/Sets/Sha2_192s.lean Ct/Sets/Sha2_192f.lean Ct/Sets/Sha2_256s.lean Ct/Sets/Sha2_256f.lean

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
    rc=0
    out=$(cd lean-hw && printf '%s\n' "$prog" | lake env lean --stdin 2>&1) || rc=$?
    good=$(printf '%s\n' "$out" | grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' || true)
    if [ "$rc" -ne 0 ] || [ "$good" -ne "$n" ] || printf '%s\n' "$out" | grep -q 'error'; then
      printf '%s\n' "$out" | head -20 >&2
      echo "hw-sha2 axiom check FAILED for kernel/guard theorems ($good of $n, rc=$rc)" >&2; exit 1
    fi
    echo "lean-hw kernel and guard theorems: $n ok"

    rc=0
    out=$(cd lean-hw && printf 'import Slhdsa.Proofs.Compress512Top\n#print axioms slhdsa.sha256_hw_active_eq\n#print axioms slhdsa.sha512_hw_active_eq\n' | lake env lean --stdin 2>&1) || rc=$?
    [ "$rc" -eq 0 ] && [ "$(printf '%s\n' "$out" | grep -c 'depends on axioms: \[propext, Quot.sound\]$')" -eq 2 ] || { printf '%s\n' "$out" >&2; echo "hw_active check FAILED (rc=$rc)" >&2; exit 1; }
    echo "lean-hw hw_active theorems: 2 ok"

    (cd lean-hw && lake build Keccakasm.ReleaseWitness Slhdsa.Proofs.Hw.Wrappers Slhdsa.Proofs.Hw512.Wrappers \
      && lake env lean --run ArmTest.lean ../vectors/arm-wrappers.txt)
    ;;

  *)
    echo "usage: $0 lean|lean-hw" >&2
    exit 2
    ;;
esac
