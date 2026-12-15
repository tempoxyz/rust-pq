#!/usr/bin/env python3
"""Fail-closed end-to-end check of the x86-64 SLH-DSA harness binary proofs. Run from anywhere:

    python3 -I lean-bin-x86/slhdsa-harness/check.py [--skip-build] [--skip-negative]

1. builds the fixture twice (two target directories) and requires identical ELFs whose hashes
   (loaded image, every verified function, the round-constant table) match fixture.json;
2. regenerates Code.lean and Image.lean, including the complete linked text, from the ELF;
3. requires direct imports of the repository's Lean specifications;
4. executes the ELF against ACVP and framing tests on all twelve parameter sets;
5. checks every executable segment and instruction boundary using the Lean image and Janus;
6. builds the complete Lean project, checks the named results and sweeps every declaration;
7. rejects forbidden constructs in the sources;
8. starts each negative control with a successful unmodified build on the same target, then
   requires a proof failure in the expected module after exactly one mutation.
Exit status 0 iff every step passes.
"""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(HERE, 'gen'))
from elfinfo import load_elf  # noqa: E402

ELF_REL = 'x86_64-unknown-linux-gnu/release/slhdsa-harness'
HEADLINE = [
    'HarnessX86.permute_correct', 'HarnessX86.permute_nonvacuous', 'HarnessX86.permute_summary',
    'HarnessX86.bcmp_correct', 'HarnessX86.memcmp_correct', 'HarnessX86.memcmp_nonvacuous',
    'HarnessX86.sponge_finish_correct', 'HarnessX86.sponge_finish_shake256',
    'HarnessX86.sponge_finish_nonvacuous', 'HarnessX86.shake256_empty_kat',
    'HarnessX86.sponge_finish_kat',
    'HarnessX86.Process.boot_valid', 'HarnessX86.Process.enter',
    'HarnessX86.Process.empty_input', 'HarnessX86.Process.short_input',
    'HarnessX86.Process.full_input', 'HarnessX86.Process.unknown_set',
    'HarnessX86.Process.jumpWords', 'HarnessX86.Process.dispatch',
    'HarnessX86.Process.Hash.Code.correct', 'HarnessX86.Process.RateCode.run',
    'HarnessX86.Process.W.Step.run', 'HarnessX86.Process.W.step16',
    'HarnessX86.Process.W.step24', 'HarnessX86.Process.W.step32',
    'HarnessX86.Process.W.Code.correct',
    'HarnessX86.Process.W.code16',
    'HarnessX86.Process.W.code24',
    'HarnessX86.Process.W.code32',
    'HarnessX86.Process.X.Code.correct',
    'HarnessX86.Process.X.code16',
    'HarnessX86.Process.X.code24',
    'HarnessX86.Process.X.code32',
    'HarnessX86.Process.keygen_shake_128s',
    'HarnessX86.Process.keygen_shake_128f',
    'HarnessX86.Process.keygen_shake_192s',
    'HarnessX86.Process.keygen_shake_192f',
    'HarnessX86.Process.keygen_shake_256s',
    'HarnessX86.Process.keygen_shake_256f',
    'HarnessX86.Process.memcpy',
    'HarnessX86.Process.Arena.Code.run',
    'HarnessX86.Process.Arena.Method.run',
    'HarnessX86.Process.Arena.grow',
    'HarnessX86.Process.memset_zero',
    'HarnessX86.Process.AtSet.shared',
    'HarnessX86.Process.Context.correct',
    'HarnessX86.Process.Stream.Code.run',
    'HarnessX86.Process.HMsg.Code.correct',
    'HarnessX86.Process.HMsg.code16',
    'HarnessX86.Process.HMsg.code24',
    'HarnessX86.Process.HMsg.code32',
    'HarnessX86.Process.Arena.growWords',
    'HarnessX86.Process.Digits.Code.correct',
    'HarnessX86.Process.Digits.code16',
    'HarnessX86.Process.Digits.code24',
    'HarnessX86.Process.Digits.code32',
    'HarnessX86.Process.Recovery.Code.correct',
    'HarnessX86.Process.Recovery.code16',
    'HarnessX86.Process.Recovery.code24',
    'HarnessX86.Process.Recovery.code32',
    'HarnessX86.Process.BaseB.Code.correct',
    'HarnessX86.Process.BaseB.codeShaSign16',
    'HarnessX86.Process.BaseB.codeShaSign24',
    'HarnessX86.Process.BaseB.codeShaSign32',
    'HarnessX86.Process.BaseB.codeShaRec16',
    'HarnessX86.Process.BaseB.codeShaRec24',
    'HarnessX86.Process.BaseB.codeShaRec32',
    'HarnessX86.Process.BaseB.codeSign16',
    'HarnessX86.Process.BaseB.codeSign24',
    'HarnessX86.Process.BaseB.codeSign32',
    'HarnessX86.Process.BaseB.codeRec16',
    'HarnessX86.Process.BaseB.codeRec24',
    'HarnessX86.Process.BaseB.codeRec32',
    'HarnessX86.Process.Forest.Code.correct',
    'HarnessX86.Process.Forest.code16',
    'HarnessX86.Process.Forest.code24',
    'HarnessX86.Process.Forest.code32',
    'HarnessX86.Process.Verify.Engine.correct',
    'HarnessX86.Process.Verify.ProgramOK.elf',
    'HarnessX86.Process.verify_shake_128s',
    'HarnessX86.Process.verify_shake_128f',
    'HarnessX86.Process.verify_shake_192s',
    'HarnessX86.Process.verify_shake_192f',
    'HarnessX86.Process.verify_shake_256s',
    'HarnessX86.Process.verify_shake_256f',
    'HarnessX86.Process.Node.Code.correct',
    'HarnessX86.Process.Node.code16',
    'HarnessX86.Process.Node.code24',
    'HarnessX86.Process.Node.code32',
    'HarnessX86.Process.Append.Code.run',
    'HarnessX86.Process.SignF.Code.correct',
    'HarnessX86.Process.SignF.code16',
    'HarnessX86.Process.SignF.code24',
    'HarnessX86.Process.SignF.code32',
    'HarnessX86.Process.Append.Code.runCached',
    'HarnessX86.Process.SignChain.Signer.correct',
    'HarnessX86.Process.SignChain.signer16',
    'HarnessX86.Process.SignChain.signer24',
    'HarnessX86.Process.SignChain.signer32',
    'HarnessX86.Process.SignTree.Signer.correct',
    'HarnessX86.Process.SignTree.signer16',
    'HarnessX86.Process.SignTree.signer24',
    'HarnessX86.Process.SignTree.signer32',
    'HarnessX86.Process.SignHT.Tail.correct',
    'HarnessX86.Process.SignHT.tail16',
    'HarnessX86.Process.SignHT.tail24',
    'HarnessX86.Process.SignHT.tail32',
    'HarnessX86.Process.Serialize.Code.correct',
    'HarnessX86.Process.Serialize.code_s16',
    'HarnessX86.Process.Serialize.code_s24',
    'HarnessX86.Process.Serialize.code_s32',
    'HarnessX86.Process.SignHT.Body.correct',
    'HarnessX86.Process.SignHT.body16',
    'HarnessX86.Process.SignHT.body24',
    'HarnessX86.Process.SignHT.body32',
    'HarnessX86.Process.SignHT.internal',
    'HarnessX86.Process.PrfMsg.Code.correct',
    'HarnessX86.Process.PrfMsg.Engine.run',
    'HarnessX86.Process.PrfMsg.Signer.correct',
    'HarnessX86.Process.PrfMsg.signer16s',
    'HarnessX86.Process.PrfMsg.signer16f',
    'HarnessX86.Process.PrfMsg.signer24s',
    'HarnessX86.Process.PrfMsg.signer24f',
    'HarnessX86.Process.PrfMsg.signer32s',
    'HarnessX86.Process.PrfMsg.signer32f',
    'HarnessX86.Process.Signing.Wrapper.elf',
    'HarnessX86.Process.sign_shake_128s',
    'HarnessX86.Process.sign_shake_128f',
    'HarnessX86.Process.sign_shake_192s',
    'HarnessX86.Process.sign_shake_192f',
    'HarnessX86.Process.sign_shake_256s',
    'HarnessX86.Process.sign_shake_256f',
    'HarnessX86.Process.Sha.table32',
    'HarnessX86.Process.Sha.table64',
    'HarnessX86.Process.Sha.allLoops',
    'HarnessX86.Process.Sha.W32.Step.correct',
    'HarnessX86.Process.Sha.W64.Step.correct',
    'HarnessX86.Process.Sha.W32.Body.correct',
    'HarnessX86.Process.Sha.W64.Body.correct',
    'HarnessX86.Process.Sha.schedule32',
    'HarnessX86.Process.Sha.W64.correct',
    'HarnessX86.Process.Sha.call32',
    'HarnessX86.Process.Sha.call64',
    'HarnessX86.Process.Sha.constantsAt',
    'HarnessX86.Process.Sha.Seed.iv512',
    'HarnessX86.Process.Sha.Seed.seed24',
    'HarnessX86.Process.Sha.Seed.seed32',
    'HarnessX86.Process.Sha.Seed.inline218c20',
    'HarnessX86.Process.Sha.Seed.inline206030',
    'HarnessX86.Process.Sha.Seed.inline225922',
    'HarnessX86.Process.Sha.Portable.compressor16',
    'HarnessX86.Process.Sha.Portable.compressor24',
    'HarnessX86.Process.Sha.Portable.compressor32',
    'HarnessX86.Process.Sha.Portable.inner',
    'HarnessX86.Process.Sha.Portable.block',
    'HarnessX86.Process.Sha.Portable.loop',
    'HarnessX86.Process.Sha.Portable.correct',
    'HarnessX86.Process.Sha.Portable.call',
    'HarnessX86.Process.Sha.Digest.transformed',
    'HarnessX86.Process.Sha.Keys.runConst',
    'HarnessX86.Process.Sha.Keys.sk_blocks',
    'HarnessX86.Process.Sha.Keys.sk_call',
    'HarnessX86.Process.Sha.Thash.runSmall',
    'HarnessX86.Process.Sha.Thash.runBig',
    'HarnessX86.Process.Sha.Thash.thash_values',
    'HarnessX86.Process.Sha.Plus.wots_pk_gen',
    'HarnessX86.Process.Sha.Plus.call',
    'HarnessX86.Process.Sha.SmallPair.correct',
    'HarnessX86.Process.Sha.Tree.xmss_node_with',
    'HarnessX86.Process.Sha.Tree.call',
    'HarnessX86.Process.Sha.Gen.Code.run',
    'HarnessX86.Process.Sha.Gen.Code.elf',
    'HarnessX86.Process.keygen_sha2_128s',
    'HarnessX86.Process.keygen_sha2_128f',
    'HarnessX86.Process.keygen_sha2_192s',
    'HarnessX86.Process.keygen_sha2_192f',
    'HarnessX86.Process.keygen_sha2_256s',
    'HarnessX86.Process.keygen_sha2_256f',
    'HarnessX86.Process.Sha.Recover.correct',
    'HarnessX86.Process.Sha.Recover.wots',
    'HarnessX86.Process.Sha.Recover.climb',
    'HarnessX86.Process.Sha.Recover.step16',
    'HarnessX86.Process.Sha.Recover.Wide.step',
    'HarnessX86.Process.Sha.Tail.run',
    'HarnessX86.Process.Sha.Stream.S32.correct',
    'HarnessX86.Process.Sha.Stream.S64.correct',
    'HarnessX86.Process.Sha.Stream.S32.call',
    'HarnessX86.Process.Sha.Stream.S64.call',
    'HarnessX86.Process.Sha.Stream.call',
    'HarnessX86.Process.Sha.Mgf.inline32',
    'HarnessX86.Process.Sha.Mgf.shared64',
    'HarnessX86.Process.Sha.Message.small_path',
    'HarnessX86.Process.Sha.Message.narrow_path',
    'HarnessX86.Process.Sha.Message.wide_path',
    'HarnessX86.Process.Sha.Message.correct',
]
ALLOWED_AXIOMS = {'propext', 'Quot.sound', 'Classical.choice'}
FORBIDDEN = re.compile(r'\b(sorry|admit|native_decide|bv_decide|implemented_by|extern)\b'
                       r'|^\s*(private\s+|protected\s+)?axiom\s|@\[\s*(implemented_by|extern)', re.M)

failures = []


def step(name, ok, detail=''):
    print(('PASS ' if ok else 'FAIL ') + name + (': ' + detail if detail else ''), flush=True)
    if not ok:
        failures.append(name)


def run(cmd, cwd=HERE, **kw):
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, **kw)


def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def headline():
    return list(HEADLINE)


def check_build(fx, elf, args):
    if '--skip-build' in args:
        step('reproducible build', False, 'skipped (--skip-build): not a full check')
        return
    r1 = run(['./build.sh'], timeout=7200)
    tmp = tempfile.mkdtemp(prefix='slhdsa-x86-target-')
    try:
        r2 = run(['./build.sh', tmp], timeout=7200)
        ok = r1.returncode == 0 and r2.returncode == 0
        if not ok:
            print(r1.stderr[-2000:], r2.stderr[-2000:])
        h1 = sha(elf) if ok else None
        h2 = sha(os.path.join(tmp, ELF_REL)) if ok else None
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    step('reproducible build (two target dirs)', ok and h1 == h2 and h1 is not None, '%s / %s' % (h1, h2))


def check_hashes(fx, elf):
    info = load_elf(elf)
    # The whole file embeds checkout-path-dependent crate disambiguators in .symtab/.strtab;
    # the loaded image (every allocated section) must match fixture.json exactly.
    step('load image sha256 (allocated sections)', info['load_sha256'] == fx['load_sha256'],
         '%s (whole ELF %s)' % (info['load_sha256'], info['elf_sha256']))
    want = {f['lean']: f for f in fx['functions']}
    ok = len(info['funcs']) == len(want)
    for f in info['funcs']:
        w = want.get(f['lean'])
        good = (w is not None and int(w['addr'], 16) == f['addr'] and w['bytes'] == f['size']
                and w['sha256'] == f['sha256'] and w['symbol'] == f['symbol'])
        od = run(['objdump', '-d', '--no-show-raw-insn', '--start-address=%#x' % f['addr'],
                  '--stop-address=%#x' % (f['addr'] + f['size']), elf])
        n = len(re.findall(r'^\s+[0-9a-f]+:\s+\S+', od.stdout, re.M)) if od.returncode == 0 else -1
        good = good and n == w['instructions']
        step('function %s: addr/size/sha256/instructions' % f['lean'], good,
             '%#x, %d bytes, %d insns' % (f['addr'], f['size'], n))
        ok = ok and good
    step('round-constant table', int(fx['rc_addr'], 16) == info['rc_addr'] and fx['rc_bytes'] == len(info['rc'])
         and fx['rc_sha256'] == info['rc_sha256'], info['rc_sha256'])
    step('compiler.txt / lean-toolchain match fixture.json',
         open(os.path.join(HERE, 'compiler.txt')).read().splitlines()[0] == fx['rustc']
         and open(os.path.join(HERE, 'lean-toolchain')).read().strip() == fx['lean_toolchain'])
    lk = open(os.path.join(HERE, 'lakefile.toml')).read()
    step('Janus revision pinned', 'rev = "%s"' % fx['janus_rev'] in lk)


def check_code(elf):
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, 'Code.lean')
        r = run([sys.executable, '-I', '-B', 'gen/emit_lean.py', elf, out])
        same = r.returncode == 0 and open(out).read() == open(os.path.join(HERE, 'HarnessX86', 'Code.lean')).read()
    step('Code.lean regenerated from ELF is identical', same)


    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, 'Image.lean')
        r = run([sys.executable, '-I', '-B', 'gen/emit_image.py', elf, out])
        same = r.returncode == 0 and open(out).read() == open(os.path.join(HERE, 'HarnessX86', 'Image.lean')).read()
    step('ELF header, PT_LOADs and complete text regenerate Image.lean', same)


SPEC_FILES = ['Keys', 'SlhDsa', 'Sha256', 'Sha512', 'Shake256']


def check_spec():
    import tomllib
    cfg = tomllib.load(open(os.path.join(HERE, 'lakefile.toml'), 'rb'))
    specs = [lib for lib in cfg['lean_lib'] if lib['name'] == 'Spec']
    step('Spec library is the shared FIPS source tree',
         len(specs) == 1 and specs[0]['srcDir'] == '../../lean'
         and sorted(specs[0]['roots']) == sorted('Spec.' + name for name in SPEC_FILES)
         and open(os.path.join(HERE, 'HarnessX86', 'Spec.lean')).read().strip() == 'import Spec.Keys')


def check_live(elf):
    r = run([sys.executable, '-I', '-B', 'gen/live_test.py', elf, os.path.join(REPO, 'vectors')], timeout=7200)
    step('live ELF test (stdin/stdout keygen/sign/verify)', r.returncode == 0,
         (r.stdout.strip().splitlines() or [r.stderr[-300:]])[-1])


def lean_sources():
    d = os.path.join(HERE, 'HarnessX86')
    return sorted(f for f in os.listdir(d) if f.endswith('.lean'))


def check_lean():
    root = open(os.path.join(HERE, 'HarnessX86.lean')).read()
    missing = [f for f in lean_sources() if 'import HarnessX86.%s\n' % f[:-5] not in root]
    step('every HarnessX86/*.lean imported by HarnessX86.lean', not missing, ','.join(missing))
    r = run(['lake', 'build'], timeout=7200)
    out = r.stdout + r.stderr
    step('lake build', r.returncode == 0 and not re.search(r'^error', out, re.M) and 'declaration uses' not in out,
         (r.stdout.strip().splitlines() or [r.stderr[-500:]])[-1])
    names = headline()
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as f:
        f.write('import HarnessX86\n' + ''.join('#print axioms %s\n' % t for t in names))
        aux = f.name
    try:
        r = run(['lake', 'env', 'lean', aux], timeout=1800)
    finally:
        os.unlink(aux)
    lines = r.stdout.splitlines()
    ok = (r.returncode == 0 and bool(names) and len(names) == len(set(names)) == len(lines))
    for name, line in zip(names, lines):
        m = re.fullmatch(r"'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
        if not m or m[1] != name or (m[2] and not set(m[2].split(', ')) <= ALLOWED_AXIOMS):
            ok = False
    step('axiom audit (%d theorems)' % len(names), ok,
         'standard axioms only' if ok else (r.stderr + r.stdout)[-2400:])


def check_image(elf):
    r = run(['lake', 'env', 'lean', '--run', 'gen/check_image.lean', elf], timeout=600)
    step('Lean image matches ELF and all RX instructions decode', r.returncode == 0,
         (r.stdout + r.stderr).strip()[-1200:])


def check_all():
    r = run(['../../scripts/kernel-bypass-ban.sh', 'HarnessX86', 'HarnessX86.lean',
             'gen/check_image.lean', *['../../lean/Spec/%s.lean' % f for f in SPEC_FILES]], timeout=120)
    step('source checks', r.returncode == 0, (r.stdout + r.stderr).strip()[-1200:])
    r = run(['../../scripts/axiom-sweep.sh', 'lean-bin-x86/slhdsa-harness', '.:HarnessX86'], timeout=7200)
    step('every harness declaration', r.returncode == 0 and 'axiom sweep: ok' in r.stdout,
         (r.stdout + r.stderr).strip()[-1200:])


def check_forbidden():
    bad = []
    files = [os.path.join('HarnessX86', f) for f in lean_sources()] + ['HarnessX86.lean']
    for fn in files:
        src = open(os.path.join(HERE, fn)).read()
        src = re.sub(r'/-.*?-/', '', src, flags=re.S)
        src = re.sub(r'--[^\n]*', '', src)
        if FORBIDDEN.search(src):
            bad.append(fn)
    step('no sorry/admit/native_decide/bv_decide/axiom/extern (%d files)' % len(files), not bad, ','.join(bad))


def mutate_list(s, name, idx):
    start = s.index('def %s : List Nat := [' % name)
    start = s.index('[', start)
    end = s.index(']', start)
    body = s[start:end]
    toks = list(re.finditer(r'0x[0-9a-f]{2}', body))
    t = toks[idx]
    v = int(t.group(), 16) ^ 0x01
    body = body[:t.start()] + '0x%02x' % v + body[t.end():]
    return s[:start] + body + s[end:]


def check_negative(args):
    if '--skip-negative' in args:
        step('negative controls', False, 'skipped (--skip-negative): not a full check')
        return
    controls = [
        ('Segments', 'permute code byte 700 flipped', 'HarnessX86/Code.lean', lambda s: mutate_list(s, 'code', 700)),
        ('Memcmp', 'bcmp code byte 20 flipped', 'HarnessX86/Code.lean', lambda s: mutate_list(s, 'bcmpCode', 20)),
        ('FinishProof', 'finish padding byte 0x1f flipped', 'HarnessX86/Code.lean', lambda s: mutate_list(s, 'finishCode', 40)),
        ('Main', 'rodata round-constant byte flipped', 'HarnessX86/Code.lean', lambda s: mutate_list(s, 'rodata', 8 * 5 + 1)),
        ('Segments', 'spec rotation changed', '../../lean/Spec/Shake256.lean',
         lambda s: s.replace('#[0,1,62,28,27,', '#[0,1,61,28,27,', 1)),
    ]
    for module, name, path, fn in controls:
        tmp = tempfile.mkdtemp(prefix='slhdsa-x86-neg-')
        try:
            d = os.path.join(tmp, 'lean-bin-x86', 'slhdsa-harness')
            os.makedirs(d)
            spec = os.path.join(tmp, 'lean', 'Spec')
            os.makedirs(spec)
            for file in SPEC_FILES:
                shutil.copy(os.path.join(REPO, 'lean', 'Spec', file + '.lean'), spec)
            for x in ['HarnessX86', 'HarnessX86.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain']:
                (shutil.copytree if os.path.isdir(os.path.join(HERE, x)) else shutil.copy)(
                    os.path.join(HERE, x), os.path.join(d, x))
            os.makedirs(os.path.join(d, '.lake'))
            shutil.copytree(os.path.join(HERE, '.lake', 'build'), os.path.join(d, '.lake', 'build'))
            os.symlink(os.path.join(HERE, '.lake', 'packages'), os.path.join(d, '.lake', 'packages'))
            p = os.path.join(d, path)
            s = open(p).read()
            s2 = fn(s)
            if s2 == s:
                step('negative control: ' + name, False, 'mutation did not apply')
                continue
            # A broken scratch tree or a failure in a dependency is not evidence.
            cmd = ['lake', 'build', 'HarnessX86.' + module]
            clean = run(cmd, cwd=d, timeout=7200)
            if clean.returncode != 0:
                step('negative control: ' + name, False, 'unmodified target failed: ' +
                     (clean.stdout + clean.stderr)[-1200:])
                continue
            open(p, 'w').write(s2)
            r = run(cmd, cwd=d, timeout=7200)
            output = r.stdout + '\n' + r.stderr
            errors = re.findall(r'^error: ([^\n]+\.lean):\d+:\d+: (.*)$', output, re.M)
            expected = 'HarnessX86/' + module + '.lean'
            ok = (r.returncode != 0 and errors and all(src.endswith(expected) for src, _ in errors)
                  and not re.search(r'out of memory|stack overflow|timed out|timeout|interrupted|'
                                    r'permission denied|failed to open|cannot allocate memory|'
                                    r'exited with code|unknown module prefix', output, re.I))
            step('negative control: ' + name, bool(ok), 'expected failure in ' + module if ok else output[-1600:])
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


def main():
    args = set(sys.argv[1:])
    try:
        fx = json.load(open(os.path.join(HERE, 'fixture.json')))
        elf = os.path.join(HERE, 'fixture', 'target', ELF_REL)
        check_build(fx, elf, args)
        check_hashes(fx, elf)
        check_code(elf)
        check_spec()
        check_live(elf)
        check_lean()
        check_image(elf)
        check_all()
        check_forbidden()
        check_negative(args)
    except Exception as e:  # fail closed
        step('unexpected exception', False, repr(e))
    print()
    print('ALL CHECKS PASSED' if not failures else 'FAILED: ' + ', '.join(failures))
    return 0 if not failures else 1


if __name__ == '__main__':
    sys.exit(main())
