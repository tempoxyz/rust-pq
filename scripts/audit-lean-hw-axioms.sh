#!/bin/sh
# Audit #print axioms for every headline theorem across lean-hw/.
# Fails if any theorem depends on any axiom other than propext, Classical.choice, Quot.sound.
set -eu
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

python3 - <<'PY'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path.cwd()
HW = ROOT / "lean-hw"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

# 1. Discover every non-symlink .lean file under lean-hw/ that declares #print axioms.
inline_files = []
for f in sorted(HW.rglob("*.lean")):
    if ".lake" in f.parts or f.is_symlink():
        continue
    txt = f.read_text(errors="ignore")
    thms = re.findall(r"^#print axioms\s+(\S+)", txt, re.M)
    if thms:
        mod = ".".join(f.relative_to(HW).with_suffix("").parts)
        inline_files.append((mod, f.relative_to(HW), thms))

# 2. Additional lean-hw headline theorems whose modules do not carry inline #print axioms.
extra_headlines = [
    ("Armstream.Proof", ["slhdsa.PlatformStream.arm256_from", "slhdsa.PlatformStream.arm512_from", "slhdsa.PlatformStream.arm512_block"]),
    ("Armstream.Providers", ["ArmStreamBinding.continue256_bound", "ArmStreamBinding.continue512_bound", "ArmStreamBinding.single512_bound"]),
    ("Armwide.RoundTrip", ["NativeArmApi.sha2_128s.roundTrip", "NativeArmApi.sha2_256f.roundTrip"]),
    ("Armwide.CachedRoundTrip", ["slhdsa.CachedArm.seeded_roundtrip"]),
    ("Buffered.Full", ["slhdsa.Buffered.Full.leaves_spec"]),
    ("Cachepath.BuiltSession", ["CacheopsRust.Public.scalar_build_and_sign_many"]),
    ("Cachepath.AppleHybrid", ["slhdsa.AppleHybrid.permutation_correct", "slhdsa.AppleHybrid.active_correct"]),
    ("Cachesearch.Proof", ["slhdsa.cache.lookup"]),
    ("Chainavx2.Top", ["slhdsa.Avx2.Chain.chains_spec"]),
    ("Chainni.Top", ["slhdsa.Intel.Chain.chains_spec"]),
    ("Chainx86.Top", ["slhdsa.X86.Dispatch.chains_spec", "slhdsa.X86.Dispatch.fallback_eq"]),
    ("Facade.EndToEnd", ["slhdsa.Suite.extracted_session", "slhdsa.Suite.extracted_verdict_iff"]),
    ("Facade.PublicSession", ["slhdsa.Suite.shake_192f_session", "slhdsa.Suite.shake_256f_session"]),
    ("Facade.ApplePublicAgreement", ["slhdsa.Suite.ApplePublic.shake_192f", "slhdsa.Suite.ApplePublic.shake_256f"]),
    ("Facade.NativeAgreement", ["slhdsa.Suite.sha2_256s_native_agreement", "slhdsa.Suite.submitted_signature_agreement"]),
    ("ForsDriver.Dispatch", ["slhdsa.ForsDriver.on_spec"]),
    ("Fused.Entry", ["slhdsa.Fused.sign_spec"]),
    ("Kadisp.Proof", ["slhdsa.Kadisp.permutation_correct"]),
    ("Kapplebulk.Top", ["slhdsa.Kapplebulk.blocks_fips"]),
    ("Kappleone.Proof", ["slhdsa.Kappleone.single_fips"]),
    ("Kappleouter.Top", ["slhdsa.PlatformShake.Apple.shake256_fips"]),
    ("Kappleperm.Proof", ["slhdsa.Kappleperm.permute_fips"]),
    ("Kavx.Top", ["slhdsa.Kavx.round_fips"]),
    ("Kavxperm.Proof", ["slhdsa.Kavxperm.permute_fips"]),
    ("Kbulk.Top", ["slhdsa.Oriented.Bulk.blocks_fips"]),
    ("Kdiag.Fips", ["slhdsa.Kdiag.even_fips", "slhdsa.Kdiag.odd_fips"]),
    ("Keccakasm.Proof", ["slhdsa.KeccakAsm.permutation_fips"]),
    ("Keccakscalar.Proof", ["slhdsa.PlatformShake.scalar_permute"]),
    ("Kmixed.Top", ["slhdsa.Kmixed.round_fips"]),
    ("Kmixedperm.Restore", ["slhdsa.Kmixedperm.restore"]),
    ("Kneon.Top", ["slhdsa.Kneon.round_fips"]),
    ("Kneonperm.Proof", ["slhdsa.Kneonperm.permute_fips"]),
    ("Koriented.Fips", ["slhdsa.Oriented.round_fips"]),
    ("Ksha3.Top", ["slhdsa.Ksha3.round_fips"]),
    ("Kspongel.Top", ["slhdsa.PlatformShake.Linux.shake256_fips"]),
    ("Kxdispatch.Proof", ["slhdsa.Kxdispatch.permutation_correct"]),
    ("Kxouter.Top", ["slhdsa.PlatformShake.X86.shake256_fips"]),
    ("Metal.VerifiedRoundTrip", ["MetalVerifiedRoundTrip.roundTrip"]),
    ("Metal.PublicSignatures", ["MetalPublicSignatures.single_sign", "MetalPublicSignatures.wrappers"]),
    ("Metal.WotsOutput", ["MetalWotsOutput.wots_rule"]),
    ("Parent256.Top", ["slhdsa.X86.Parent.fors_parents_spec"]),
    ("PeerEquality.Library", ["slhdsa.PeerCall.shake_192s_peer", "slhdsa.PeerCall.shake_256f_peer"]),
    ("Platformadapter.Proof", ["slhdsa.PlatformAdapter.sign_into_spec"]),
    ("Prehash.Proof", ["slhdsa.prehash.framing"]),
    ("Prehash.Digest", ["slhdsa.prehash.digest.hash_slh_complete_rust"]),
    ("RcSlhSha2.Proof", ["slhdsa.RcSlhSha2.suite_is_fips"]),
    ("Rcarmcode.Proof", ["slhdsa.RcArmCode.armstream_contract"]),
    ("Rcarmcode.Proof512", ["slhdsa.RcArmCode.S512.armstream_contract"]),
    ("Rcarmcode.Linked", ["slhdsa.RcArmCode.Linked.linked_add_equivalent"]),
    ("Rcsoft.Proof", ["slhdsa.RcSoftProof.armstream_contract"]),
    ("Rcsoft256.Proof", ["slhdsa.RcSoft256Proof.armstream_contract"]),
    ("S512driver.Top", ["slhdsa.X86.Stream.Eight512.prescheduled512"]),
    ("S512schedule.Proof", ["slhdsa.X86.Stream.Eight512.schedule"]),
    ("S8driver.Top", ["slhdsa.X86.Stream.Eight.prescheduled256"]),
    ("S8table.Top", ["slhdsa.X86.Stream.Eight.table_fips"]),
    ("S8word.Proof", ["slhdsa.X86.Stream.Eight.expand_fips"]),
    ("Segmented.Continued", ["slhdsa.Segmented.continued_spec"]),
    ("Shakeabs.Top", ["slhdsa.PlatformShake.shake256_fips"]),
    ("Shakebatch.WidthEightSession", ["slhdsa.WidthEight.generated_accepts", "slhdsa.WidthEight.seeded_accepts"]),
    ("Shakeopt.ForsWideSignature", ["Shakeopt.ForsWideSignature.sign_fips"]),
    ("Shakeopt.Segmented", ["Shakeopt.Segmented.slh_sign_spec", "Shakeopt.Segmented.slh_verify_spec"]),
    ("Streamround.Proof", ["slhdsa.X86.Stream.round256_spec", "slhdsa.X86.Stream.round512_spec"]),
    ("Streamscalar.Top", ["slhdsa.X86.Stream.scalar256", "slhdsa.X86.Stream.scalar512"]),
    ("Streamstep.Proof", ["slhdsa.X86.Stream.read_word256", "slhdsa.X86.Stream.read_word512"]),
    ("Streamvector.Top", ["slhdsa.X86.Stream.prescheduled512"]),
    ("Treehash.Proof", ["slhdsa.X86.TreeHash.hash2_fips"]),
    ("Wots.Driver", ["slhdsa.X86.Wots.endpoints_fips"]),
    ("Wots.Recovery", ["slhdsa.X86.Wots.recover_fips"]),
    ("Wotsapi.Fallback", ["slhdsa.X86.Wots.Api.recover_fips"]),
    ("Wotswide.Recovery", ["slhdsa.X86.Wots.Wide.recover_fips"]),
    ("Wotsx86.Proof", ["slhdsa.X86.Wots.Checked.endpoints_fips", "slhdsa.X86.Wots.Checked.recover_fips"]),
    ("X86key.Sets", ["slhdsa.X86.Key.sha2_128s.keygen_fips", "slhdsa.X86.Key.sha2_256f.keygen_fips"]),
    ("X86remainder.Proof", ["slhdsa.X86.Stream.remainder256", "slhdsa.X86.Stream.remainder512"]),
    ("X86stream.Top", ["slhdsa.X86.Stream.stream256", "slhdsa.X86.Stream.stream512"]),
    ("Xfors.Top", ["slhdsa.X86.Fors.subtree_fips"]),
    ("Xmsskeys.Top", ["slhdsa.X86.XmssKeys.keys_fips"]),
    ("Xmssroot.Top", ["slhdsa.X86.XmssRoot.batch_root_fips"]),
]

all_mods = sorted({m for m, _, _ in inline_files} | {m for m, _ in extra_headlines})
print(f"Building {len(all_mods)} lean-hw headline modules...")
build = subprocess.run(["lake", "build", *all_mods], cwd=HW, capture_output=True, text=True)
if build.returncode != 0:
    print(build.stdout, file=sys.stderr)
    print(build.stderr, file=sys.stderr)
    print("FAIL: lake build failed for lean-hw headline modules", file=sys.stderr)
    sys.exit(build.returncode)

def check_axioms_output(expected_count, output):
    failures = []
    for line in output.splitlines():
        if "error:" in line:
            failures.append(f"Lean error: {line}")
    seen = 0
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", output):
        seen += 1
    for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output, re.S):
        seen += 1
        thm = m.group(1)
        axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
        bad = [a for a in axs if a not in ALLOWED]
        if bad:
            failures.append(f"{thm}: disallowed axiom(s) {bad} (full list: {axs})")
    if seen != expected_count:
        failures.append(f"expected {expected_count} #print axioms reports, saw {seen}")
    return seen, failures

def audit_inline(item):
    mod, rel, thms = item
    proc = subprocess.run(["lake", "env", "lean", str(rel)], cwd=HW, capture_output=True, text=True)
    combined = proc.stdout + "\n" + proc.stderr
    seen, fails = check_axioms_output(len(thms), combined)
    if proc.returncode != 0:
        fails.append(f"exit code {proc.returncode}")
    return (str(rel), seen, fails)

def audit_extra(item):
    mod, thms = item
    prog = f"import {mod}\n" + "".join(f"#print axioms {t}\n" for t in thms)
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=HW, input=prog, capture_output=True, text=True)
    combined = proc.stdout + "\n" + proc.stderr
    seen, fails = check_axioms_output(len(thms), combined)
    if proc.returncode != 0:
        fails.append(f"exit code {proc.returncode}")
    return (mod, seen, fails)

total_checked = 0
all_failures = []

with ThreadPoolExecutor(max_workers=6) as ex:
    for label, seen, fails in ex.map(audit_inline, inline_files):
        total_checked += seen
        if fails:
            all_failures.append((label, fails))
    for label, seen, fails in ex.map(audit_extra, extra_headlines):
        total_checked += seen
        if fails:
            all_failures.append((label, fails))

if all_failures:
    print(f"FAIL: lean-hw axiom audit failed on {len(all_failures)} module(s):", file=sys.stderr)
    for mod, fails in all_failures:
        for f in fails:
            print(f"  {mod}: {f}", file=sys.stderr)
    sys.exit(1)

print(f"lean-hw extended axiom audit OK: {total_checked} headline theorems across {len(all_mods)} modules depend only on subsets of [propext, Classical.choice, Quot.sound].")
PY
