#!/bin/bash
# Tracking check against VCVio #1400: the clone is the commit in vcvio.rev, the build succeeds,
# Tracking/ has no forbidden token, and the headline depends on the standard axioms only.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
fail=0
v=../../.tools/VCVio-1400

echo "== 0. ../../.tools/VCVio-1400 is a clean checkout of vcvio.rev =="
rev=$(tr -d '[:space:]' < vcvio.rev)
head=$(git -C "$v" rev-parse HEAD 2>/dev/null || echo missing)
if [ "$head" != "$rev" ]; then echo "FAIL: $v is at $head, vcvio.rev says $rev"; fail=1
elif ! dirty=$(git -C "$v" status --porcelain --untracked-files=no 2>&1); then echo "FAIL: git status failed: $dirty"; fail=1
elif [ -n "$dirty" ]; then echo "FAIL: $v has local changes"; fail=1
else echo "clean checkout of $rev"; fi

echo "== 1. build =="
lake build 2>&1 | tail -1
[ "${PIPESTATUS[0]}" = 0 ] || { echo "FAIL: build"; fail=1; }

echo "== 2. forbidden tokens outside comments in Tracking/ =="
hits=$(grep -rnwE "sorry|axiom|native_decide|bv_decide" Tracking.lean Tracking | grep -vE ":[0-9]+:\s*(--|/-|\*)" || true)
if [ -n "$hits" ]; then echo "FAIL:"; echo "$hits"; fail=1; else echo "none"; fi

echo "== 3. #print axioms =="
cat > .lake/Ax.lean <<'EOL'
import Tracking
#print axioms SLHDSA.SHAKE128s.slhDsa_qrom_sufCma_27
#print axioms ShakeSecurity.Fips205.rust_shake128s_qrom_sufCma_27
EOL
ax_rc=0
ax=$(lake env lean .lake/Ax.lean 2>&1) || ax_rc=$?
echo "$ax"
[ "$ax_rc" = 0 ] || { echo "FAIL: lean axiom check exited $ax_rc"; fail=1; }
n=$(echo "$ax" | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]")
[ "$n" = 2 ] || { echo "FAIL: expected 2 headlines on [propext, Classical.choice, Quot.sound]"; fail=1; }

[ $fail = 0 ] && echo "CHECK PASSED" || echo "CHECK FAILED"
exit $fail
