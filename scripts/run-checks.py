#!/usr/bin/env python3
"""Run the standalone proof checkers (scripts/check-*.py, scripts/check-*.sh).

`scripts/check.sh` is the end-to-end gate and runs a fixed subset. This runner
covers the whole set, in parallel, keeps one log per checker, sorts each
failure into a kind (a pinned source changed, a Lean build failed, ...), and
compares a run against an earlier one, so a change can be judged by the
checkers it newly breaks rather than by the ones that already failed.

    scripts/run-checks.py                          every checker
    scripts/run-checks.py --changed main           the checkers that read a file changed since main
    scripts/run-checks.py -k cache-sort            the checkers whose name contains `cache-sort`
    scripts/run-checks.py --baseline OLD.json      also report what changed against an earlier run
    scripts/run-checks.py --list --changed main    print the selection and stop

Each run writes `<out>/summary.json`, `<out>/summary.md` and `<out>/logs/<checker>.log`.
The exit status is 1 if any selected checker fails (with `--baseline`: if any
checker that passed there fails now), else 0.
"""
import argparse
import concurrent.futures
import datetime
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = ROOT / 'scripts'
# The umbrella gate and this runner are not checkers.
EXCLUDED = {'check.sh', 'run-checks.py'}

# Failure kinds, matched in order against the last lines of the log. The first
# match wins; `other` is the fallback. Keep the patterns aligned with the
# messages the checkers raise.
KINDS = (
    ('timeout', re.compile(r'^TIMEOUT after', re.M)),
    # A program the checker runs is absent (subprocess could not start it).
    ('missing-tool', re.compile(
        r"_execute_child[\s\S]*FileNotFoundError|"
        r"command not found|toolchain '[^']+' is not installed|"
        r"target may not be installed|can't find crate for `(?:core|std)`")),
    # Before rust-build: lake also prints `error: build failed`.
    ('lean-build', re.compile(
        r'^error: .*\.lean:\d+:\d+|^✖ |lake build .* failed|'
        r'Some required targets logged failures', re.M)),
    ('rust-build', re.compile(r'^error(?:\[E\d+\])?: ', re.M)),
    ('source-pin', re.compile(
        r'(?:source|comparator|body|bodies|snippet|fingerprint|text|pinned)[^\n]*(?:changed|mismatch|differ)',
        re.I)),
    ('llvm-pin', re.compile(r'LLVM|\.ll\b|IR\b|disassembl|objdump', re.I)),
)


def discover():
    found = sorted(p for p in [*SCRIPTS.glob('check-*.py'), *SCRIPTS.glob('check-*.sh')]
                   if p.name not in EXCLUDED)
    return found


def script_index():
    """Every script a checker can load, by file name."""
    files = [*SCRIPTS.glob('*.py'), *SCRIPTS.glob('*.sh'), *SCRIPTS.glob('*/*.py'), *SCRIPTS.glob('*/*.sh')]
    return {p.name: p for p in files}


def closure(checker, index, texts):
    """The checker and every script it names, transitively."""
    seen, todo = set(), [checker.name]
    while todo:
        name = todo.pop()
        if name in seen or name not in index:
            continue
        seen.add(name)
        text = texts[name]
        todo.extend(other for other in index if other != name and other in text)
    return seen


def changed_files(rev):
    out = subprocess.run(['git', '-C', str(ROOT), 'diff', '--name-only', rev, '--'],
                         check=True, capture_output=True, text=True).stdout
    return [line for line in out.splitlines() if line]


def path_keys(path):
    """The spellings under which a checker may name `path`: the path below
    `rust/src/` (or the repository path) and, for files with a unique enough
    name, its last two components."""
    keys = {path}
    for prefix in ('rust/src/', 'rust/', 'lean-hw/', 'lean/'):
        if path.startswith(prefix):
            keys.add(path[len(prefix):])
    if path.startswith('rust/src/') and path.endswith('.rs'):
        stem = path[len('rust/src/'):-3]
        if stem.endswith('/mod'):
            stem = stem[:-4]
        if stem not in ('lib', 'mod'):
            keys.add('crate::' + stem.replace('/', '::') + '::')
    parts = path.split('/')
    if len(parts) >= 2:
        keys.add('/'.join(parts[-2:]))
    # A bare `mod.rs` or `lib.rs` names nothing on its own.
    return {k for k in keys if '/' in k or k not in ('mod.rs', 'lib.rs')}


def select(args):
    checkers = discover()
    if args.k:
        checkers = [c for c in checkers if any(k in c.name for k in args.k)]
    if args.changed:
        index = script_index()
        texts = {name: p.read_text(errors='ignore') for name, p in index.items()}
        changed = changed_files(args.changed)
        keys = set().union(*(path_keys(f) for f in changed)) or set()
        rust_touched = any(f.startswith(("rust/src/", "aeneas-patches/")) or f == "rust/Cargo.toml" for f in changed)
        compat_touched = any(f.startswith("compat/src/") or f == "compat/Cargo.toml" for f in changed)
        picked = []
        for c in checkers:
            reach = closure(c, index, texts)
            if (
                any(k in texts[n] for n in reach for k in keys)
                or (rust_touched and c.name == "check-translations.sh")
                or (compat_touched and c.name == "check-compat-proof.sh")
            ):
                picked.append(c)
        checkers = picked
    return checkers


def classify(log):
    tail = '\n'.join(log.splitlines()[-60:])
    for kind, pattern in KINDS:
        if pattern.search(tail):
            return kind
    return 'other'


def last_error(log):
    lines = [l for l in log.splitlines() if l.strip()]
    for line in reversed(lines):
        if re.match(r'^\w*(Error|Exception)\b|^error|^✖|^TIMEOUT', line):
            return line.strip()[:300]
    return (lines[-1].strip() if lines else '')[:300]


def _shell(checker):
    """The interpreter named by the script's `#!` line (`sh` when absent)."""
    first = checker.read_text().split('\n', 1)[0]
    return 'bash' if first.startswith('#!') and 'bash' in first else 'sh'


def run_one(checker, logs, timeout, extra):
    cmd = [sys.executable, str(checker)] if checker.suffix == '.py' else [_shell(checker), str(checker)]
    cmd += extra
    start = time.monotonic()
    log_path = logs / f'{checker.name}.log'
    with log_path.open('w') as log:
        log.write(f'$ {" ".join(cmd)}\n')
        log.flush()
        try:
            proc = subprocess.run(cmd, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT,
                                  timeout=timeout, env={**os.environ, 'PYTHONUNBUFFERED': '1'})
            code = proc.returncode
        except subprocess.TimeoutExpired:
            log.write(f'\nTIMEOUT after {timeout}s\n')
            code = None
    text = log_path.read_text(errors='replace')
    status = 'pass' if code == 0 else 'fail'
    return {
        'checker': checker.name,
        'status': status,
        'kind': None if status == 'pass' else classify(text),
        'error': None if status == 'pass' else last_error(text),
        'seconds': round(time.monotonic() - start, 1),
        'log': str(log_path.relative_to(ROOT)) if log_path.is_relative_to(ROOT) else str(log_path),
    }


def compare(results, baseline):
    before = {r['checker']: r['status'] for r in baseline['results']}
    out = {'newly_failing': [], 'newly_passing': [], 'still_failing': [], 'new_checker_failing': []}
    for r in results:
        old = before.get(r['checker'])
        if r['status'] == 'fail':
            key = 'newly_failing' if old == 'pass' else 'still_failing' if old == 'fail' else 'new_checker_failing'
            out[key].append(r['checker'])
        elif old == 'fail':
            out['newly_passing'].append(r['checker'])
    return out


def markdown(summary):
    lines = [f"# Checker run {summary['started']}", '',
             f"{summary['passed']} passed, {summary['failed']} failed of {summary['selected']} "
             f"(commit {summary['commit']}{', dirty' if summary['dirty'] else ''})", '']
    if summary.get('comparison'):
        for key, names in summary['comparison'].items():
            if names:
                lines += [f"## {key.replace('_', ' ')} ({len(names)})", '', *[f'- `{n}`' for n in names], '']
    failures = [r for r in summary['results'] if r['status'] == 'fail']
    if failures:
        lines += ['## Failures by kind', '', '| checker | kind | last error |', '|---|---|---|']
        for r in sorted(failures, key=lambda r: (r['kind'], r['checker'])):
            err = (r['error'] or '').replace('|', '\\|')
            lines.append(f"| `{r['checker']}` | {r['kind']} | {err} |")
    return '\n'.join(lines) + '\n'


def git(*args):
    return subprocess.run(['git', '-C', str(ROOT), *args], capture_output=True, text=True).stdout.strip()


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('-k', action='append', help='select checkers whose file name contains this text (repeatable)')
    ap.add_argument('--changed', metavar='REV', help='select checkers that read a file changed since REV')
    ap.add_argument('-j', '--jobs', type=int, default=max(1, (os.cpu_count() or 2) // 4),
                    help='checkers run at once (each one already builds in parallel)')
    ap.add_argument('--timeout', type=int, default=3600, help='seconds per checker')
    ap.add_argument('--out', type=Path, help='output directory (default target/checks/<time>)')
    ap.add_argument('--baseline', type=Path, help='summary.json of an earlier run to compare against')
    ap.add_argument('--list', action='store_true', help='print the selected checkers and stop')
    ap.add_argument('--reclassify', type=Path, metavar='OUT',
                    help='rebuild OUT/summary.{json,md} from its logs (after editing KINDS) and stop')
    ap.add_argument('extra', nargs='*', help='arguments passed to every checker (after --)')
    args = ap.parse_args()

    if args.reclassify:
        path = args.reclassify / 'summary.json'
        summary = json.loads(path.read_text())
        for r in summary['results']:
            if r['status'] == 'fail':
                text = (args.reclassify / 'logs' / f"{r['checker']}.log").read_text(errors='replace')
                r['kind'], r['error'] = classify(text), last_error(text)
        if args.baseline:
            summary['comparison'] = compare(summary['results'], json.loads(args.baseline.read_text()))
        path.write_text(json.dumps(summary, indent=2) + '\n')
        (args.reclassify / 'summary.md').write_text(markdown(summary))
        print(args.reclassify / 'summary.md')
        return 0

    checkers = select(args)
    if args.list:
        print('\n'.join(c.name for c in checkers))
        return 0

    started = datetime.datetime.now().strftime('%Y%m%dT%H%M%S')
    out = args.out or ROOT / 'target' / 'checks' / started
    logs = out / 'logs'
    logs.mkdir(parents=True, exist_ok=True)

    results = []
    # check-translations.sh rewrites lean/ files in place; run it outside the concurrent pool.
    serial = [c for c in checkers if c.name == 'check-translations.sh']
    parallel = [c for c in checkers if c.name != 'check-translations.sh']
    done = 0
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        futures = {pool.submit(run_one, c, logs, args.timeout, args.extra): c for c in parallel}
        for fut in concurrent.futures.as_completed(futures):
            done += 1
            r = fut.result()
            results.append(r)
            mark = 'ok  ' if r['status'] == 'pass' else f"FAIL [{r['kind']}]"
            print(f"[{done}/{len(checkers)}] {mark} {r['checker']} ({r['seconds']}s)", flush=True)
    for c in serial:
        done += 1
        r = run_one(c, logs, args.timeout, args.extra)
        results.append(r)
        mark = 'ok  ' if r['status'] == 'pass' else f"FAIL [{r['kind']}]"
        print(f"[{done}/{len(checkers)}] {mark} {r['checker']} ({r['seconds']}s)", flush=True)
    results.sort(key=lambda r: r['checker'])

    summary = {
        'started': started,
        'commit': git('rev-parse', '--short', 'HEAD'),
        'dirty': bool(git('status', '--porcelain', '--untracked-files=no')),
        'selected': len(results),
        'passed': sum(r['status'] == 'pass' for r in results),
        'failed': sum(r['status'] == 'fail' for r in results),
        'results': results,
    }
    regressions = None
    if args.baseline:
        summary['comparison'] = compare(results, json.loads(args.baseline.read_text()))
        regressions = summary['comparison']['newly_failing']
    (out / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    (out / 'summary.md').write_text(markdown(summary))
    print(f"\n{summary['passed']} passed, {summary['failed']} failed; report: {out / 'summary.md'}")
    if regressions is not None:
        print(f'{len(regressions)} newly failing against the baseline')
        return 1 if regressions else 0
    return 1 if summary['failed'] else 0


if __name__ == '__main__':
    sys.exit(main())
