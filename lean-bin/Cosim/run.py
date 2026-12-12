#!/usr/bin/env python3
"""Execute each word on a Linux arm64 CPU, then replay both sides of the
trace with three ISA models. --qemu is for local development, never CI.
"""
import argparse
import os
from pathlib import Path
import platform
import struct
import subprocess
import tempfile
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from sites import generate
from portable import Image, ROOT, require

BRIDGE = ROOT / 'cross-check/sail/bridge'
RECORD = 3648
POST = 32 + (RECORD-32)//2


def run(cmd, cwd=ROOT, **opts):
    print('+', *cmd, flush=True)
    subprocess.run(cmd, cwd=cwd, check=True, **opts)


def inventory(trace, rows, cases):
    require(trace.stat().st_size == RECORD * len(rows)*cases, 'truncated or extra records')
    with trace.open('rb') as f:
        for addr, word in rows:
            flags = set()
            for i in range(cases):
                rec = f.read(RECORD)
                site, it, op, base = struct.unpack_from('<4Q', rec)
                require((site, it, op) == (addr, i, word), 'trace does not match pinned ELF')
                sp, pc, flag = struct.unpack_from('<3Q', rec, 32 + 31*8)
                require(sp == base+384 and sp % 16 == pc % 4 == 0, 'bad native context')
                flags.add(flag)
            require(flags == set(range(16)), 'incomplete initial NZCV coverage')


def sensitivity(cmd, trace, tmp):
    name = cmd[0].name if len(cmd) == 1 else cmd[1]
    # Output-only mutations must be reported as such, not just fail to launch.
    with trace.open('rb') as f:
        first = f.read(RECORD)
    for label, offset in [('X0', 0), ('SP', 31*8), ('PC', 32*8), ('NZCV', 33*8),
                          ('Q0', 34*8), ('memory+0', 98*8)]:
        wrong = bytearray(first)
        wrong[POST + offset] ^= 1
        bad = tmp/'flipped'
        bad.write_bytes(wrong)
        proc = subprocess.run([*cmd, bad, '1'], text=True, capture_output=True)
        require(proc.returncode == 1 and 'MISMATCH' in proc.stderr and label in proc.stderr,
                f'{name} missed {label} corruption: {proc.stderr[:300]}')
    print(f'{name}: rejected 6/6 altered outputs')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--qemu', action='store_true', help='explicitly substitute QEMU for hardware')
    parser.add_argument('--cases', type=int, default=64)
    args = parser.parse_args()
    require(32 < args.cases <= 4096, 'need all 32 edge inputs plus random states')
    require(platform.system() == 'Linux', 'Linux ucontext required')
    if args.qemu:
        require(not os.getenv('CI'), 'CI requires real arm64 hardware')
        print('Development comparison: QEMU, NOT hardware')
    else:
        require(platform.machine() == 'aarch64', 'native arm64 runner required')
    rows = Image().rows()
    run(['python3', '-I', '-B', 'gen/portable.py', '--check'])
    run(['lake', 'build', 'arm64-step'])
    run(['lake', 'build', 'bridge-step'], BRIDGE)
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        generate(tmp)
        exe = tmp/'cpu'
        cc = 'aarch64-linux-gnu-gcc' if args.qemu else 'gcc'
        run([cc, '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-mgeneral-regs-only',
             '-static', '-I', str(tmp), 'Cosim/native.c', str(tmp/'sites.S'), '-o', str(exe)])
        trace = tmp/'trace'
        with trace.open('wb') as output:
            run((['qemu-aarch64', '-cpu', 'max'] if args.qemu else []) +
                [str(exe), str(args.cases)], stdout=output)
        inventory(trace, rows, args.cases)
        bridge = BRIDGE / '.lake/build/bin/bridge-step'
        for model in [[ROOT / '.lake/build/bin/arm64-step'], [bridge, 'rpq'], [bridge, 'sail']]:
            run([*model, str(trace), str(len(rows)*args.cases)])
            sensitivity(model, trace, tmp)
    print(f'OK: {len(rows)} sites, {len(set(w for _,w in rows))} distinct words, '
          f'{len(rows)*args.cases} comparisons per model against '
          f'{"QEMU" if args.qemu else "native AArch64"}')


if __name__ == '__main__':
    main()
