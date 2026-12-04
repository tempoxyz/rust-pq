#!/usr/bin/env python3
"""Run clippy on every feature set and target the crate supports, with every
warning an error. The lint levels live in rust/Cargo.toml `[lints]`; this
script only chooses where to apply them.

    scripts/clippy.py              the full matrix
    scripts/clippy.py --host       the host target only (fast)

The cross targets need their standard library:
`rustup target add <target>`. A missing one is reported, not skipped.
"""
import argparse
import itertools
import subprocess
import sys
from pathlib import Path

CRATE = Path(__file__).resolve().parent.parent / 'rust'

# Each opt-in feature on its own, and the combinations that change which code
# is compiled (`platform-sha2` replaces kernels; `parallel` adds the workers).
FEATURES = (
    '',
    'hazmat',
    'prehash',
    'hw-sha2',
    'hw-sha2,hazmat',
    'platform-sha2,hazmat',
    'parallel,prehash,hazmat',
)

# The host, plus every target the proof checkers emit code for: each selects
# different `cfg(target_arch, target_vendor, ...)` kernels.
TARGETS = (
    None,
    'aarch64-apple-darwin',
    'aarch64-unknown-linux-gnu',
    'x86_64-apple-darwin',
    'x86_64-unknown-linux-gnu',
    'x86_64-pc-windows-msvc',
    'i686-unknown-linux-gnu',
    'powerpc64-unknown-linux-gnu',
)


def installed_targets():
    out = subprocess.run(['rustup', 'target', 'list', '--installed'],
                         capture_output=True, text=True, check=True, cwd=CRATE)
    return set(out.stdout.split())


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--host', action='store_true', help='check the host target only')
    args = ap.parse_args()

    targets = (None,) if args.host else TARGETS
    missing = sorted(t for t in targets if t and t not in installed_targets())
    if missing:
        print('missing standard libraries; run: rustup target add ' + ' '.join(missing), file=sys.stderr)
        return 2

    failed = []
    for target, features in itertools.product(targets, FEATURES):
        cmd = ['cargo', 'clippy', '--all-targets', '--quiet']
        if features:
            cmd += ['--features', features]
        if target:
            cmd += ['--target', target]
        cmd += ['--', '-D', 'warnings']
        label = f"{target or 'host'} [{features or 'default'}]"
        print(f'clippy {label}', flush=True)
        if subprocess.run(cmd, cwd=CRATE).returncode:
            failed.append(label)
    if failed:
        print('clippy failed on: ' + ', '.join(failed), file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
