#!/bin/sh
# One check for what a verifier runs: `verify`, `hash_slh_verify`, and
# `hash_slh_verify_prehashed` across all 12 SLH-DSA FIPS 205 parameter sets
# (6 SHA-2 and 6 SHAKE) on x86-64, and `verify` across all 12 parameter sets
# on AArch64, as the crate verify/ builds it for Linux.
#
# Passing means, for each of the two targets:
#
#   - all 12 `sets::*::verify` functions and `prehash::hash_slh_verify*` were
#     translated afresh from rust/ by Charon and Aeneas, for that target and
#     the feature verify/ selects, and Lean checked that they return exactly
#     what FIPS 205 specifies and do not panic, with no axioms beyond propext,
#     Classical.choice, Quot.sound;
#   - every other translated file those functions reach was also compared with
#     a fresh translation for that target (step 3 fails on one that was not);
#   - what is left to trust is the list in verify/proof/<target>.txt, and it has
#     not changed: the hand-written models of processor instructions, the
#     processor-feature constants, and the FIPS 205 specification in lean/Spec.
#
# It does not cover signing, key generation, macOS or Windows: scripts/check.sh
# does. It also trusts what every such proof trusts: Lean, Charon and Aeneas,
# rustc, and the Aeneas model of the Rust core library.
set -eu
cd "$(dirname "$0")/.."
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
x86=x86_64-unknown-linux-gnu
arm=aarch64-unknown-linux-gnu

# The NIST vectors through verify/, and the build of slhdsa each target gets.
job_tests() {
  (cd verify && cargo test --release --locked)
  python3 - <<'PY'
import re, subprocess, tomllib
from pathlib import Path
rust_dir = str(Path("rust").resolve())
verify_dir = str(Path("verify").resolve())
rust_locked = {
    (pkg["name"], pkg["version"], pkg["source"], pkg["checksum"])
    for pkg in tomllib.loads(Path("rust/Cargo.lock").read_text()).get("package", [])
    if pkg.get("source") and pkg.get("checksum")
}
verify_locked = {}
for pkg in tomllib.loads(Path("verify/Cargo.lock").read_text()).get("package", []):
    verify_locked.setdefault((pkg["name"], pkg["version"]), []).append((pkg.get("source"), pkg.get("checksum")))
line_re = re.compile(r"^(\S+) v(\S+)(?: \(([^)]+)\))? \[([^\]]*)\](?: \(\*\))?$")
for target, wanted in (("x86_64-unknown-linux-gnu", "cache,hw-sha2,platform-sha2,prehash,simd"), ("aarch64-unknown-linux-gnu", "hw-sha2")):
    subprocess.run(["cargo", "check", "--quiet", "--release", "--locked", "--target", target,
                    "--manifest-path", "verify/Cargo.toml"], check=True)
    tree = subprocess.run(["cargo", "tree", "--color", "never", "--locked", "--target", target, "--edges", "normal", "--prefix", "none",
                           "--format", "{p} [{f}]", "--manifest-path", "verify/Cargo.toml"],
                          check=True, capture_output=True, text=True).stdout
    seen = set()
    for raw in tree.splitlines():
        line = raw.strip()
        if not line:
            continue
        match = line_re.fullmatch(line)
        if not match:
            raise SystemExit(f"{target}: unexpected cargo tree line: {line!r}")
        seen.add(match.groups())
    if not any(name == "slhdsa" for name, _, _, _ in seen):
        raise SystemExit(f"{target}: slhdsa missing from cargo tree")
    for name, version, origin, features in seen:
        if name == "slhdsa":
            if origin is None or str(Path(origin).resolve()) != rust_dir:
                raise SystemExit(f"{target}: slhdsa origin {origin!r} != {rust_dir!r}")
            if features != wanted:
                raise SystemExit(f"{target}: slhdsa is built with [{features}], the proofs are of [{wanted}]")
        elif name == "slhdsa-verify":
            if origin is None or str(Path(origin).resolve()) != verify_dir:
                raise SystemExit(f"{target}: slhdsa-verify origin {origin!r} != {verify_dir!r}")
        else:
            if origin is not None:
                raise SystemExit(f"{target}: {name} {version} has non-registry origin {origin!r}")
            # The proofs translate slhdsa's dependencies at the exact source and checksum rust/Cargo.lock names.
            entries = verify_locked.get((name, version), [])
            if len(entries) != 1:
                raise SystemExit(f"{target}: {name} {version} has {len(entries)} entries in verify/Cargo.lock")
            source, checksum = entries[0]
            if not source or not checksum or (name, version, source, checksum) not in rust_locked:
                raise SystemExit(f"{target}: {name} {version} ({source}, {checksum}) is not in rust/Cargo.lock")
    print(f"{target}: compiles; slhdsa with [{wanted}]; dependencies match rust/Cargo.lock checksums")
PY
}
if [ "${1:-}" = --job ] && [ "$#" -eq 2 ]; then
  "job_$2"
  exit 0
fi
[ "$#" -eq 0 ] || { echo "usage: scripts/check-verify.sh" >&2; exit 2; }

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
logs=${CHECK_LOGS:-$scratch/logs}
bound="$scratch/bound"
: > "$bound"
export KERNEL_SCOPE=verify BOUND_TRANSLATIONS="$bound"
step() { printf '\n== %s\n' "$1"; }
# The Lean build directories, which nothing may write while the checks of step 2 run.
frozen="--frozen lean/.lake/build --frozen lean-hw/.lake/build --frozen .tools/aeneas/backends/lean/.lake/build"

step "1. Lean: the proofs build"
# Everything a check below imports. Lake does not stop two builds from compiling
# the same module at once, so the checks must find nothing left to build:
# scripts/parallel.py --frozen fails the run if one of them built anything.
kernels_lean=$(./scripts/check-platform-proof.sh --modules lean)
kernels_hw=$(./scripts/check-platform-proof.sh --modules lean-hw)
{
  (cd lean && lake build $kernels_lean Spec.PreHash) &&
  (cd lean-hw && lake build Slhdsa X86platform.Public Shakebatch.Sets Shakebatch.X86NativeVerify \
     Shakebatch.X86SegmentedVerify Shakebatch.Available Prehash.X86Digest \
     Cachepath.NativeVerify.Active Cachepath.NativeVerify.Words \
     Cachepath.NativeVerify.ForsIndices Cachepath.NativeVerify.ForsPayload Cachepath.NativeVerify.ForsRows \
     Cachepath.NativeVerify.ForsLeafHash Cachepath.NativeVerify.ForsParents Cachepath.NativeVerify.ForsPairFips \
     Cachepath.NativeVerify.ForsRecovery Cachepath.NativeVerify.ForsPadding Cachepath.NativeVerify.ForsDigest \
     Cachepath.NativeVerify.WotsDispatch Shakeopt.WotsRefill \
     Rcni.Top Rcavx.Top X86stream.Top Segmented.Instances \
     Segmentedapi.Top Keccakasm.ReleaseWitness Slhdsa.Proofs.Hw.Wrappers Slhdsa.Proofs.Hw512.Wrappers Paired.Wrappers \
     $kernels_hw)
} > "$scratch/lean.log" 2>&1 || { tail -40 "$scratch/lean.log"; echo "FAILED: the Lean build"; exit 1; }
echo "lean and lean-hw: every module the checks import is built"

step "2. the checks, at the same time"
# binding          both targets: all 12 pure verify + HashSLH-DSA prehash theorems against
#                  fresh translations on x86-64, and all 12 pure verify theorems on AArch64,
#                  and what they rest on (verify/proof/<target>.txt)
# kernel-*         x86-64 and AArch64: each SHA-2 and x86 SHAKE kernel against a fresh translation
# Prehashdigest-x86  x86-64: HashSLH-DSA prehash framing/digest translation + axiom audit
# NativeVerify-*   x86-64: active-lane SHAKE FORS/WOTS verifier + sort_descending translations + axioms
# Rcni ... Segmentedapi
#                  x86-64: the RustCrypto compression functions it falls back to, and the
#                  message digest. Each compares the stored translation named after it with
#                  a fresh one for x86_64-unknown-linux-gnu, and stops if they differ.
# tests            verify/: the NIST vectors, and the build of slhdsa each target gets
# wrappers         AArch64: the hand-written model of the wrappers, on the cases recorded
#                  from a processor
# The slow ones are listed first so that they start first.
{
  printf 'binding\tpython3 scripts/check-verify-binding.py --no-build --needs "%s"\n' "$scratch/needs"
  for name in $(./scripts/check-platform-proof.sh --list); do
    printf 'kernel-%s\tsh scripts/check-platform-proof.sh --job %s\n' "$name" "$name"
  done
  printf 'Prehashdigest-x86\tpython3 scripts/check-prehash-digest.py --no-build --target %s --feature platform-sha2 --bound "%s"\n' "$x86" "$bound"
  printf 'NativeVerify-active\tpython3 scripts/check-native-verify-active.py --no-build --target %s --bound "%s"\n' "$x86" "$bound"
  printf 'NativeVerify-fors\tpython3 scripts/check-native-verify-fors.py --no-build --target %s --bound "%s"\n' "$x86" "$bound"
  printf 'NativeVerify-wots\tpython3 scripts/check-native-wots-recovery.py --no-build --target %s --bound "%s"\n' "$x86" "$bound"
  printf 'Shakeopt-sort\tpython3 scripts/check-shake-wots-refill.py --sort-only --no-build --target %s --bound "%s"\n' "$x86" "$bound"
  printf 'Rcni\tpython3 scripts/check-rustcrypto-shani.py && echo "Rcni %s" >> "%s"\n' "$x86" "$bound"
  printf 'Rcavx\tpython3 scripts/check-rustcrypto-avx2.py && echo "Rcavx %s" >> "%s"\n' "$x86" "$bound"
  printf 'Rcdispatch\tpython3 scripts/check-x86-sha-dispatch.py --target %s && echo "Rcdispatch %s" >> "%s"\n' "$x86" "$x86" "$bound"
  printf 'Segmented\t./scripts/check-segmented-continuation.py && echo "Segmented %s" >> "%s"\n' "$x86" "$bound"
  printf 'Segmentedapi\t./scripts/check-segmented-api-proof.py && echo "Segmentedapi %s" >> "%s"\n' "$x86" "$bound"
  printf 'tests\tsh scripts/check-verify.sh --job tests\n'
  printf 'wrappers\tcd lean-hw && lake env lean --run ArmTest.lean ../vectors/arm-wrappers.txt\n'
} | python3 scripts/parallel.py $frozen "$logs"

step "3. what the checks covered"
grep "test result\|compiles;" "$logs/tests.log"
echo "$(sort -u "$bound" | wc -l | tr -d ' ') translations compared with fresh ones, $(cat "$logs"/kernel-*.log | grep -c "^'.*' depends on axioms: \[propext, Classical.choice, Quot.sound\]$") kernel theorems on the standard axioms"
grep -E "^[a-z0-9_]+-unknown-linux-gnu: " "$logs/binding.log"
python3 scripts/check-verify-binding.py --covered "$scratch/needs" --bound "$bound"
tail -1 "$logs/wrappers.log"

printf '\nverify: all checks passed. What is trusted: verify/proof/*.txt\n'
