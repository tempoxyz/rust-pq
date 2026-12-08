#!/usr/bin/env python3
"""Paired x86_64 CI benchmark harness for slhdsa feature-flag and optimization work.

Runs interleaved baseline (base-ref) vs candidate (HEAD) rounds on the same VM so
host heterogeneity and drift cancel out, pinning single-threaded modes to an
available permitted CPU with taskset while letting `parallel` modes use runner
cores. Outputs:
  - Markdown report (stdout or --summary-out for GITHUB_STEP_SUMMARY)
  - Raw CSV samples (flushed per round) and structured JSON statistics (--out-dir)
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import os
import platform
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

FAST_SETS = (
    "sha2_128f",
    "sha2_192f",
    "sha2_256f",
    "sha2_128s",
    "shake_128f",
    "shake_256f",
)

ALL_SETS = (
    "sha2_128s",
    "sha2_128f",
    "sha2_192s",
    "sha2_192f",
    "sha2_256s",
    "sha2_256f",
    "shake_128s",
    "shake_128f",
    "shake_192s",
    "shake_192f",
    "shake_256s",
    "shake_256f",
)

SHA2_SETS = tuple(s for s in ALL_SETS if s.startswith("sha2_"))
SHAKE_SETS = tuple(s for s in ALL_SETS if s.startswith("shake_"))

# Statistically significant change band: paired 95% bootstrap CI must stay outside +-2%.
NOISE_BAND_PCT = 2.0
# Minimum paired rounds for a 95% confidence interval on the median:
# exact coverage of [min, max] for n i.i.d. observations is 1 - 2 * 0.5^n
# (n=5 -> 93.75%, n=6 -> 96.875% >= 95%).
MIN_CI_ROUNDS = 6
MAX_ROUNDS = 100
BASE_OPS = ("keygen", "sign", "verify")
CACHED_OPS = ("keygen_cached", "sign_cached", "sign_cached_d2")


@dataclass(frozen=True)
class ModeSpec:
    name: str
    features: str
    rustflags: str
    pinned: bool
    cached: bool
    rustcrypto: bool


def expected_ops(mode: ModeSpec) -> tuple[str, ...]:
    if mode.cached and not mode.rustcrypto:
        return BASE_OPS + CACHED_OPS
    return BASE_OPS


def default_modes(include_native: bool) -> list[ModeSpec]:
    modes = [
        ModeSpec("portable", "", "", pinned=True, cached=False, rustcrypto=False),
        ModeSpec("platform-sha2", "platform-sha2", "", pinned=True, cached=True, rustcrypto=False),
        ModeSpec("parallel", "parallel", "", pinned=False, cached=True, rustcrypto=False),
        ModeSpec("rustcrypto", "platform-sha2", "", pinned=True, cached=False, rustcrypto=True),
    ]
    if include_native:
        modes.insert(
            2,
            ModeSpec(
                "platform-native",
                "platform-sha2",
                "-C target-cpu=native",
                pinned=True,
                cached=True,
                rustcrypto=False,
            ),
        )
    return modes


def select_pin_cpu() -> int | None:
    """Choose a permitted CPU from the process affinity mask and verify taskset works."""
    if shutil.which("taskset") is None:
        return None
    if hasattr(os, "sched_getaffinity"):
        try:
            permitted = sorted(os.sched_getaffinity(0))
        except OSError:
            permitted = [0]
    else:
        permitted = [0]
    for cpu in permitted:
        proc = subprocess.run(
            ["taskset", "-c", str(cpu), "true"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        if proc.returncode == 0:
            return cpu
    return None


def collect_host_info() -> dict[str, object]:
    model = platform.processor() or "unknown"
    flags: list[str] = []
    cpuinfo = Path("/proc/cpuinfo")
    if cpuinfo.exists():
        for line in cpuinfo.read_text(errors="replace").splitlines():
            if line.startswith("model name") and ":" in line:
                model = line.split(":", 1)[1].strip()
            elif line.startswith("flags") and ":" in line:
                flags = line.split(":", 1)[1].strip().split()
                break
    interesting = ("sse2", "sse4_1", "avx2", "sha_ni", "avx512f", "avx512bw", "avx512vl")
    isa = {f: (f in flags) for f in interesting}
    rustc_v = subprocess.check_output(["rustc", "-vV"], text=True).strip()
    rustc_line = rustc_v.splitlines()[0] if rustc_v else "unknown"
    pin_cpu = select_pin_cpu()
    return {
        "os": platform.platform(),
        "arch": platform.machine(),
        "cpu_model": model,
        "cpus": os.cpu_count() or 1,
        "isa": isa,
        "rustc": rustc_line,
        "taskset": pin_cpu is not None,
        "pin_cpu": pin_cpu,
    }


def file_sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def build_bench_bin(
    repo_root: Path,
    features: str,
    rustflags: str,
    target_dir: Path,
) -> Path:
    cargo = os.environ.get("CARGO", "cargo")
    crate_dir = repo_root / "rust"
    cmd = [
        cargo,
        "bench",
        "--locked",
        "--bench",
        "platforms",
        "--no-run",
        "--message-format=json-render-diagnostics",
        "--target-dir",
        str(target_dir),
    ]
    if features:
        cmd.extend(["--features", features])
    env = os.environ.copy()
    base_flags = env.get("RUSTFLAGS", "").strip()
    remap_flag = f"--remap-path-prefix={repo_root.resolve()}=/src"
    combined_flags = " ".join(part for part in (base_flags, rustflags, remap_flag) if part).strip()
    if combined_flags:
        env["RUSTFLAGS"] = combined_flags
    else:
        env.pop("RUSTFLAGS", None)

    proc = subprocess.run(
        cmd,
        cwd=crate_dir,
        env=env,
        stdout=subprocess.PIPE,
        text=True,
        check=True,
    )
    for line in proc.stdout.splitlines():
        if not line.startswith("{"):
            continue
        msg = json.loads(line)
        if msg.get("executable") and msg.get("target", {}).get("name") == "platforms":
            return Path(msg["executable"])
    raise RuntimeError(f"Cargo produced no platforms bench executable in {crate_dir}")


def stage_binaries(
    bins: dict[str, Path],
    stage_dir: Path,
    rev_tag: str,
) -> dict[str, Path]:
    """Copy executables to equal-length paths so argv[0] layout matches across base/head."""
    stage_dir.mkdir(parents=True, exist_ok=True)
    staged: dict[str, Path] = {}
    copied: dict[Path, Path] = {}
    for mode_name, src in bins.items():
        dst = stage_dir / f"{mode_name}_{rev_tag}"
        if src in copied:
            if dst.exists():
                dst.unlink()
            os.link(copied[src], dst)
        else:
            shutil.copy2(src, dst)
            copied[src] = dst
        staged[mode_name] = dst
    return staged


def probe_binary_info(exe: Path) -> dict[str, object] | None:
    proc = subprocess.run([str(exe), "--info"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if proc.returncode != 0:
        return None
    for line in proc.stderr.splitlines():
        line = line.strip()
        if line.startswith("{") and line.endswith("}"):
            return json.loads(line)
    return None


def run_sample(
    exe: Path,
    mode: ModeSpec,
    round_idx: int,
    msg_bytes: int,
    sets: tuple[str, ...],
    pin_cpu: int | None,
    verify_peer: bool,
) -> list[tuple[str, str, int, int]]:
    cmd: list[str] = []
    if mode.pinned and pin_cpu is not None:
        cmd.extend(["taskset", "-c", str(pin_cpu)])
    cmd.extend([str(exe), str(round_idx), str(msg_bytes), "all", f"--sets={','.join(sets)}"])
    if mode.rustcrypto:
        cmd.append("rustcrypto")
    else:
        if mode.cached:
            cmd.append("--cached")
        if verify_peer and round_idx == 0:
            cmd.append("--verify-peer")
    out = subprocess.check_output(cmd, text=True)
    rows: list[tuple[str, str, int, int]] = []
    for rec in csv.reader(out.splitlines()):
        if len(rec) != 4:
            continue
        set_name, op, r_str, ns_str = rec
        rows.append((set_name, op, int(r_str), int(ns_str)))
    return rows


def percentile(sorted_vals: list[float], p: float) -> float:
    if not sorted_vals:
        return float("nan")
    if len(sorted_vals) == 1:
        return sorted_vals[0]
    idx = p * (len(sorted_vals) - 1)
    lo = int(math.floor(idx))
    hi = int(math.ceil(idx))
    if lo == hi:
        return sorted_vals[lo]
    frac = idx - lo
    return sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac


def summarize_samples(values: list[int]) -> dict[str, float]:
    s = sorted(float(v) for v in values)
    med = statistics.median(s)
    p25 = percentile(s, 0.25)
    p75 = percentile(s, 0.75)
    iqr = p75 - p25
    mad = statistics.median([abs(x - med) for x in s])
    return {
        "n": len(s),
        "median_ns": med,
        "min_ns": s[0],
        "max_ns": s[-1],
        "iqr_ns": iqr,
        "mad_pct": (100.0 * mad / med) if med > 0 else 0.0,
    }


def paired_delta_stats(
    base_by_round: dict[int, int],
    head_by_round: dict[int, int],
    identical_binary: bool = False,
    seed: int = 20261205,
    resamples: int = 2000,
) -> dict[str, object] | None:
    common = sorted(set(base_by_round) & set(head_by_round))
    if not common:
        return None
    ratios = [head_by_round[r] / base_by_round[r] for r in common if base_by_round[r] > 0]
    if not ratios:
        return None
    med_pct = (statistics.median(ratios) - 1.0) * 100.0
    rng = random.Random(seed)
    k = len(ratios)
    if k < MIN_CI_ROUNDS:
        return {
            "pairs": k,
            "delta_pct": med_pct,
            "ci_lo_pct": None,
            "ci_hi_pct": None,
            "identical_binary": identical_binary,
            "verdict": "identical_binary" if identical_binary else "inconclusive",
        }
    boots = sorted(
        (statistics.median(rng.choices(ratios, k=k)) - 1.0) * 100.0
        for _ in range(resamples)
    )
    ci_lo = percentile(boots, 0.025)
    ci_hi = percentile(boots, 0.975)

    if identical_binary:
        verdict = "identical_binary"
    elif ci_hi < -NOISE_BAND_PCT:
        verdict = "faster"
    elif ci_lo > NOISE_BAND_PCT:
        verdict = "slower"
    else:
        verdict = "same"
    return {
        "pairs": k,
        "delta_pct": med_pct,
        "ci_lo_pct": ci_lo,
        "ci_hi_pct": ci_hi,
        "identical_binary": identical_binary,
        "verdict": verdict,
    }


def fmt_time(ns: float) -> str:
    if ns >= 1_000_000.0:
        return f"{ns / 1_000_000.0:.2f} ms"
    if ns >= 1_000.0:
        return f"{ns / 1_000.0:.1f} us"
    return f"{ns:.0f} ns"


def fmt_delta(d: dict[str, object]) -> str:
    pct = float(d["delta_pct"])
    verdict = str(d["verdict"])
    if d["ci_lo_pct"] is None or d["ci_hi_pct"] is None:
        return f"{pct:+.1f}% (n={int(d['pairs'])}, {verdict})"
    lo = float(d["ci_lo_pct"])
    hi = float(d["ci_hi_pct"])
    tag = {
        "faster": "FASTER",
        "slower": "SLOWER",
        "same": "same",
        "identical_binary": "identical binary",
    }.get(verdict, verdict)
    return f"{pct:+.1f}% [{lo:+.1f}%, {hi:+.1f}%] ({tag})"


def resolve_git_ref(ref: str) -> tuple[str, str]:
    """Resolve a git ref or SHA to (full_sha, short_sha), trying origin/<ref> as fallback."""
    candidates = [ref]
    if not ref.startswith("origin/") and not ref.startswith("refs/"):
        candidates.append(f"origin/{ref}")
    for cand in candidates:
        proc = subprocess.run(
            ["git", "rev-parse", "--verify", "--quiet", f"{cand}^{{commit}}"],
            cwd=ROOT,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
        )
        if proc.returncode == 0:
            full_sha = proc.stdout.strip()
            short_sha = subprocess.check_output(
                ["git", "rev-parse", "--short", full_sha], cwd=ROOT, text=True
            ).strip()
            return full_sha, short_sha
    tried = ", ".join(candidates)
    raise ValueError(f"Could not resolve --base-ref '{ref}' (tried: {tried})")


def build_all_modes(
    repo_root: Path,
    modes: list[ModeSpec],
    target_root: Path,
) -> dict[str, Path]:
    """Build each distinct (features, rustflags) binary once."""
    cache: dict[tuple[str, str], Path] = {}
    bins: dict[str, Path] = {}
    for mode in modes:
        key = (mode.features, mode.rustflags)
        if key not in cache:
            flags_tag = "native" if mode.rustflags else "default"
            subdir = target_root / flags_tag
            cache[key] = build_bench_bin(repo_root, mode.features, mode.rustflags, subdir)
        bins[mode.name] = cache[key]
    return bins


def resolve_sets(profile: str, family: str, explicit_sets: str | None) -> tuple[str, ...]:
    if explicit_sets:
        chosen = tuple(s.strip() for s in explicit_sets.split(",") if s.strip())
        invalid = [s for s in chosen if s not in ALL_SETS]
        if invalid:
            raise ValueError(f"Unknown parameter set(s): {', '.join(invalid)}")
        return chosen
    base = FAST_SETS if profile == "fast" else ALL_SETS
    if family == "sha2":
        return tuple(s for s in base if s in SHA2_SETS)
    if family == "shake":
        return tuple(s for s in base if s in SHAKE_SETS)
    return base


def main() -> int:
    t_start = time.monotonic()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=("fast", "full"), default="fast")
    parser.add_argument("--family", choices=("all", "sha2", "shake"), default="all")
    parser.add_argument("--sets", default=None, help="Comma-separated parameter sets override")
    parser.add_argument(
        "--rounds",
        type=int,
        default=None,
        help=f"Measured rounds (1-{MAX_ROUNDS}; >={MIN_CI_ROUNDS} for 95%% CI; default: 7 fast, 9 full)",
    )
    parser.add_argument("--msg-bytes", type=int, default=32)
    parser.add_argument("--base-ref", default=None, help="Git ref/SHA to run paired comparison against")
    parser.add_argument("--include-native", action="store_true", help="Also bench -C target-cpu=native")
    parser.add_argument("--modes", default=None, help="Comma-separated subset of modes to run")
    parser.add_argument("--out-dir", type=Path, default=None)
    parser.add_argument("--summary-out", type=Path, default=None)
    parser.add_argument(
        "--time-budget-secs",
        type=float,
        default=None,
        help="Optional soft wall-clock budget in seconds; stops starting new rounds before timeout and saves completed results",
    )
    parser.add_argument(
        "--fail-on-regression-pct",
        type=float,
        default=None,
        help="Optional gate: fail if any paired 95%% CI lower bound exceeds this slowdown percentage (requires a complete paired comparison)",
    )
    args = parser.parse_args()

    rounds = args.rounds if args.rounds is not None else (7 if args.profile == "fast" else 9)
    if rounds < 1 or rounds > MAX_ROUNDS:
        raise ValueError(f"--rounds must be between 1 and {MAX_ROUNDS}")
    if args.fail_on_regression_pct is not None and args.fail_on_regression_pct < 0.0:
        raise ValueError("--fail-on-regression-pct must be >= 0")

    sets = resolve_sets(args.profile, args.family, args.sets)
    modes = default_modes(args.include_native)
    if args.modes:
        wanted = {m.strip() for m in args.modes.split(",") if m.strip()}
        modes = [m for m in modes if m.name in wanted]
        if not modes:
            raise ValueError(f"No valid modes matched --modes={args.modes}")
    mode_index = {m.name: idx for idx, m in enumerate(modes)}

    host = collect_host_info()
    pin_cpu: int | None = host["pin_cpu"] if isinstance(host["pin_cpu"], int) else None
    head_sha = subprocess.check_output(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT, text=True).strip()
    base_sha: str | None = None
    base_note: str | None = None
    identical_modes: set[str] = set()
    completed_rounds = 0
    budget_stopped = False

    csv_fieldnames = ["rev", "sha", "msg_bytes", "mode", "set", "op", "round", "warmup", "ns_per_op"]
    csv_fh = None
    csv_writer = None
    if args.out_dir:
        args.out_dir.mkdir(parents=True, exist_ok=True)
        csv_fh = (args.out_dir / "samples.csv").open("w", newline="", encoding="utf-8")
        csv_writer = csv.DictWriter(csv_fh, fieldnames=csv_fieldnames)
        csv_writer.writeheader()
        csv_fh.flush()

    try:
        with tempfile.TemporaryDirectory(prefix="slhdsa-x86-bench-") as tmp:
            tmp_path = Path(tmp)
            head_target = Path(os.environ.get("BENCH_HEAD_TARGET_DIR", str(ROOT / "rust" / "target")))
            print(f"[bench-x86] building HEAD ({head_sha}) modes={[m.name for m in modes]}", file=sys.stderr)
            raw_head_bins = build_all_modes(ROOT, modes, head_target / "ci-bench-head")
            head_bins = stage_binaries(raw_head_bins, tmp_path / "bins", "head")

            dispatch_info: dict[str, object] = {}
            for m in modes:
                if not m.rustcrypto:
                    info = probe_binary_info(head_bins[m.name])
                    if info:
                        dispatch_info[m.name] = info

            base_bins: dict[str, Path] | None = None
            base_wt: Path | None = None
            if args.base_ref:
                try:
                    base_full_sha, base_sha = resolve_git_ref(args.base_ref)
                    base_wt = tmp_path / "base-wt"
                    subprocess.run(
                        ["git", "worktree", "add", "--detach", str(base_wt), base_full_sha],
                        cwd=ROOT,
                        check=True,
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.PIPE,
                        text=True,
                    )
                    print(f"[bench-x86] building base ({base_sha})", file=sys.stderr)
                    raw_base_bins = build_all_modes(base_wt, modes, head_target / "ci-bench-base")
                    cand_base_bins = stage_binaries(raw_base_bins, tmp_path / "bins", "base")
                    first_mode = modes[0].name
                    if probe_binary_info(cand_base_bins[first_mode]) is None:
                        base_note = (
                            f"Base commit `{base_sha}` predates `--sets`/`--cached` flags in "
                            "`rust/benches/platforms.rs`; reporting HEAD-only metrics until merged."
                        )
                        print(f"[bench-x86] {base_note}", file=sys.stderr)
                    else:
                        base_bins = cand_base_bins
                        for m in modes:
                            if file_sha256(head_bins[m.name]) == file_sha256(base_bins[m.name]):
                                identical_modes.add(m.name)
                except (ValueError, subprocess.CalledProcessError) as exc:
                    detail = getattr(exc, "stderr", None) or str(exc)
                    base_note = f"Skipped base comparison against `{args.base_ref}`: {detail}"
                    print(f"[bench-x86] {base_note}", file=sys.stderr)

            samples: dict[str, dict[str, dict[str, dict[str, dict[int, int]]]]] = {
                "head": defaultdict(lambda: defaultdict(lambda: defaultdict(dict))),
                "base": defaultdict(lambda: defaultdict(lambda: defaultdict(dict))),
            }

            round_durations: list[float] = []
            try:
                for r in range(0, rounds + 1):
                    if r > 0 and args.time_budget_secs is not None:
                        elapsed = time.monotonic() - t_start
                        est_next = statistics.median(round_durations) if round_durations else 0.0
                        if elapsed + est_next > args.time_budget_secs:
                            budget_stopped = True
                            print(
                                f"[bench-x86] stopping before round {r}/{rounds} to stay within "
                                f"{args.time_budget_secs:.0f}s time budget (elapsed {elapsed:.1f}s)",
                                file=sys.stderr,
                            )
                            break

                    r_start = time.monotonic()
                    round_modes = list(modes)
                    random.Random(20261205 + r).shuffle(round_modes)

                    round_rows: list[dict[str, object]] = []
                    for mode in round_modes:
                        if base_bins is not None:
                            flip = (r + mode_index[mode.name]) % 2 == 1
                            revs = ["base", "head"] if flip else ["head", "base"]
                        else:
                            revs = ["head"]
                        for rev in revs:
                            exe = head_bins[mode.name] if rev == "head" else base_bins[mode.name]
                            rows = run_sample(
                                exe,
                                mode,
                                r,
                                args.msg_bytes,
                                sets,
                                pin_cpu,
                                verify_peer=(rev == "head"),
                            )
                            for set_name, op, round_num, ns in rows:
                                if r > 0:
                                    samples[rev][mode.name][set_name][op][round_num] = ns
                                round_rows.append(
                                    {
                                        "rev": rev,
                                        "sha": head_sha if rev == "head" else (base_sha or ""),
                                        "msg_bytes": args.msg_bytes,
                                        "mode": mode.name,
                                        "set": set_name,
                                        "op": op,
                                        "round": round_num,
                                        "warmup": int(r == 0),
                                        "ns_per_op": ns,
                                    }
                                )
                    if csv_writer is not None and csv_fh is not None:
                        csv_writer.writerows(round_rows)
                        csv_fh.flush()
                    if r > 0:
                        completed_rounds = r
                        round_durations.append(time.monotonic() - r_start)
                    print(
                        f"[bench-x86] completed round {r}/{rounds}" + (" (warmup)" if r == 0 else ""),
                        file=sys.stderr,
                    )
            finally:
                if base_wt is not None and base_wt.exists():
                    subprocess.run(
                        ["git", "worktree", "remove", "--force", str(base_wt)],
                        cwd=ROOT,
                        stdout=subprocess.DEVNULL,
                        stderr=subprocess.DEVNULL,
                    )
    finally:
        if csv_fh is not None:
            csv_fh.close()

    summary: dict[str, dict[str, dict[str, dict[str, object]]]] = {}
    paired: dict[str, dict[str, dict[str, dict[str, object]]]] = {}
    regressions: list[tuple[str, str, str, dict[str, object]]] = []
    improvements: list[tuple[str, str, str, dict[str, object]]] = []
    missing_head: list[tuple[str, str, str]] = []
    uncompared: list[tuple[str, str, str]] = []
    inconclusive: list[tuple[str, str, str]] = []

    for mode in modes:
        m = mode.name
        summary[m] = {}
        paired[m] = {}
        exp_ops = expected_ops(mode)
        for s in sets:
            summary[m][s] = {}
            paired[m][s] = {}
            observed_ops = sorted(set(exp_ops) | set(samples["head"][m][s].keys()))
            for op in observed_ops:
                head_r = samples["head"][m][s].get(op, {})
                if not head_r:
                    if op in exp_ops and not mode.rustcrypto:
                        missing_head.append((m, s, op))
                        if base_bins is not None:
                            uncompared.append((m, s, op))
                    continue
                summary[m][s][op] = summarize_samples(list(head_r.values()))
                if base_bins is not None:
                    base_r = samples["base"][m][s].get(op, {})
                    delta = (
                        paired_delta_stats(base_r, head_r, identical_binary=(m in identical_modes))
                        if base_r
                        else None
                    )
                    if delta is None:
                        if op in exp_ops and not mode.rustcrypto:
                            uncompared.append((m, s, op))
                    else:
                        paired[m][s][op] = delta
                        if not mode.rustcrypto:
                            if delta["verdict"] == "slower":
                                regressions.append((m, s, op, delta))
                            elif delta["verdict"] == "faster":
                                improvements.append((m, s, op, delta))
                            elif delta["verdict"] == "inconclusive":
                                inconclusive.append((m, s, op))

    isa_on = [k for k, v in host["isa"].items() if v]
    pin_desc = f"`taskset -c {pin_cpu}`" if pin_cpu is not None else "unpinned"
    lines: list[str] = []
    round_label = f"{completed_rounds}/{rounds}" if budget_stopped else f"{completed_rounds}"
    lines.append(
        f"## x86_64 Benchmarks (`{head_sha}`, profile `{args.profile}`, {round_label} paired rounds, {args.msg_bytes}B msg)"
    )
    lines.append("")
    lines.append(
        f"- **Host:** `{host['cpu_model']}` ({host['cpus']} vCPUs, `{host['arch']}`, "
        f"ISA: `{', '.join(isa_on) or 'none'}`, pinning: {pin_desc})"
    )
    lines.append(f"- **Toolchain:** `{host['rustc']}`")
    if dispatch_info:
        parts = []
        for mname, info in dispatch_info.items():
            feats = [f for f in ("hw_sha2", "simd", "cache", "threads", "platform_sha2", "parallel") if info.get(f)] or ["portable"]
            parts.append(f"`{mname}` (features={'+'.join(feats)}, workers={info.get('workers')})")
        lines.append(f"- **Runtime dispatch:** {'; '.join(parts)}")
    if base_bins is not None and base_sha:
        ident_note = f"; byte-identical binaries: {', '.join(sorted(identical_modes))}" if identical_modes else ""
        lines.append(
            f"- **Comparison:** paired interleaved `head ({head_sha})` vs `base ({base_sha})` "
            f"(+-{NOISE_BAND_PCT:.0f}% noise band, 95% paired bootstrap CI, min {MIN_CI_ROUNDS} rounds{ident_note})"
        )
    elif base_note:
        lines.append(f"- **Comparison:** {base_note}")
    if budget_stopped:
        lines.append(
            f"- **Time budget:** stopped after {completed_rounds}/{rounds} measured rounds "
            f"(budget {args.time_budget_secs:.0f}s) so partial results were preserved."
        )
    if missing_head:
        preview = ", ".join(f"`{m}/{s}/{op}`" for m, s, op in missing_head[:8])
        more = f" (+{len(missing_head) - 8} more)" if len(missing_head) > 8 else ""
        lines.append(f"- **Missing HEAD samples ({len(missing_head)}):** {preview}{more}")
    lines.append("")

    if base_bins is not None:
        if regressions or improvements:
            lines.append("### Statistically Significant Changes (95% CI outside +-2%)")
            lines.append("")
            lines.append("| Mode | Set | Op | Base median | Head median | Paired delta (95% CI) |")
            lines.append("| --- | --- | --- | ---: | ---: | --- |")
            for m, s, op, delta in sorted(regressions, key=lambda x: -float(x[3]["delta_pct"])) + sorted(
                improvements, key=lambda x: float(x[3]["delta_pct"])
            ):
                base_med = summarize_samples(list(samples["base"][m][s][op].values()))["median_ns"]
                head_med = float(summary[m][s][op]["median_ns"])
                lines.append(
                    f"| `{m}` | `{s}` | `{op}` | {fmt_time(base_med)} | {fmt_time(head_med)} | {fmt_delta(delta)} |"
                )
            lines.append("")
        elif uncompared or inconclusive:
            reasons = []
            if uncompared:
                reasons.append(f"{len(uncompared)} uncompared operation(s)")
            if inconclusive:
                reasons.append(
                    f"{len(inconclusive)} inconclusive operation(s) (< {MIN_CI_ROUNDS} paired rounds)"
                )
            lines.append(f"### Paired Changes: incomplete ({'; '.join(reasons)})")
            lines.append("")
        else:
            lines.append("### Paired Changes: none outside +-2% noise band")
            lines.append("")

        if uncompared:
            preview = ", ".join(f"`{m}/{s}/{op}`" for m, s, op in uncompared[:8])
            more = f" (+{len(uncompared) - 8} more)" if len(uncompared) > 8 else ""
            lines.append(f"- **Uncompared expected operations ({len(uncompared)}):** {preview}{more}")
            lines.append("")

    non_peer_modes = [m.name for m in modes if not m.rustcrypto]
    has_peer = any(m.rustcrypto for m in modes)
    lines.append("### Feature-Flag Matrix (median time, MAD%)")
    lines.append("")
    hdr = ["Set", "Op"] + [f"`{m}`" for m in non_peer_modes]
    if has_peer:
        hdr.append("`rustcrypto`")
        if "platform-sha2" in non_peer_modes:
            hdr.append("`platform` vs `rc`")
    lines.append("| " + " | ".join(hdr) + " |")
    lines.append("| --- | --- |" + " ---: |" * (len(hdr) - 2))

    for s in sets:
        for op in BASE_OPS:
            row = [f"`{s}`", f"`{op}`"]
            for m in non_peer_modes:
                st = summary.get(m, {}).get(s, {}).get(op)
                if st:
                    cell = f"{fmt_time(float(st['median_ns']))} ({float(st['mad_pct']):.1f}%)"
                    d = paired.get(m, {}).get(s, {}).get(op)
                    if d and d["verdict"] in ("faster", "slower"):
                        cell += f" **{float(d['delta_pct']):+.1f}%**"
                    row.append(cell)
                else:
                    row.append("-")
            if has_peer:
                pst = summary.get("rustcrypto", {}).get(s, {}).get(op)
                row.append(fmt_time(float(pst["median_ns"])) if pst else "-")
                if "platform-sha2" in non_peer_modes:
                    ost = summary.get("platform-sha2", {}).get(s, {}).get(op)
                    if ost and pst and float(ost["median_ns"]) > 0:
                        speedup = float(pst["median_ns"]) / float(ost["median_ns"])
                        row.append(f"{speedup:.2f}x")
                    else:
                        row.append("-")
            lines.append("| " + " | ".join(row) + " |")
    lines.append("")

    cached_modes = [m.name for m in modes if m.cached]
    if cached_modes:
        lines.append("### Cached Signing (`TopTreeCache`)")
        lines.append("")
        chdr = ["Set", "Op"] + [f"`{m}`" for m in cached_modes]
        lines.append("| " + " | ".join(chdr) + " |")
        lines.append("| --- | --- |" + " ---: |" * len(cached_modes))
        for s in sets:
            for op in CACHED_OPS:
                row = [f"`{s}`", f"`{op}`"]
                for m in cached_modes:
                    st = summary.get(m, {}).get(s, {}).get(op)
                    if st:
                        cell = f"{fmt_time(float(st['median_ns']))} ({float(st['mad_pct']):.1f}%)"
                        d = paired.get(m, {}).get(s, {}).get(op)
                        if d and d["verdict"] in ("faster", "slower"):
                            cell += f" **{float(d['delta_pct']):+.1f}%**"
                        row.append(cell)
                    else:
                        row.append("-")
                lines.append("| " + " | ".join(row) + " |")
        lines.append("")

    md = "\n".join(lines) + "\n"
    print(md)

    if args.summary_out:
        args.summary_out.parent.mkdir(parents=True, exist_ok=True)
        with args.summary_out.open("a", encoding="utf-8") as fh:
            fh.write(md)

    if args.out_dir:
        (args.out_dir / "summary.md").write_text(md, encoding="utf-8")
        payload = {
            "host": host,
            "head_sha": head_sha,
            "base_sha": base_sha,
            "profile": args.profile,
            "requested_rounds": rounds,
            "rounds": completed_rounds,
            "budget_stopped": budget_stopped,
            "msg_bytes": args.msg_bytes,
            "sets": list(sets),
            "dispatch": dispatch_info,
            "identical_modes": sorted(identical_modes),
            "missing_head": missing_head,
            "uncompared": uncompared,
            "inconclusive": inconclusive,
            "summary": summary,
            "paired": paired,
        }
        (args.out_dir / "results.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    if args.fail_on_regression_pct is not None:
        thresh = args.fail_on_regression_pct
        if base_bins is None:
            print(
                f"[bench-x86] FAIL: --fail-on-regression-pct={thresh} requires a completed paired baseline comparison",
                file=sys.stderr,
            )
            return 2
        if missing_head or uncompared or inconclusive:
            print(
                f"[bench-x86] FAIL: --fail-on-regression-pct={thresh} requires complete CI coverage "
                f"(missing_head={len(missing_head)}, uncompared={len(uncompared)}, inconclusive={len(inconclusive)})",
                file=sys.stderr,
            )
            return 2
        breaches = []
        for mode in modes:
            if mode.rustcrypto or mode.name in identical_modes:
                continue
            for s in sets:
                for op, delta in paired.get(mode.name, {}).get(s, {}).items():
                    lo = delta.get("ci_lo_pct")
                    if lo is not None and float(lo) > thresh:
                        breaches.append((mode.name, s, op, delta))
        if breaches:
            print(f"[bench-x86] FAIL: {len(breaches)} regression(s) exceeded +{thresh:.1f}% CI bound", file=sys.stderr)
            return 2

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
