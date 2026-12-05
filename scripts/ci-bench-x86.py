#!/usr/bin/env python3
"""Paired x86_64 CI benchmark harness for slhdsa feature-flag and optimization work.

Runs interleaved baseline (base-ref) vs candidate (HEAD) rounds on the same VM so
host heterogeneity and drift cancel out, pinning single-threaded modes to CPU 0
with taskset while letting `parallel` modes use runner cores. Outputs:
  - Markdown report (stdout or --summary-out for GITHUB_STEP_SUMMARY)
  - Raw CSV samples and structured JSON statistics (--out-dir)
"""
from __future__ import annotations

import argparse
import csv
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
MIN_CI_ROUNDS = 3


@dataclass(frozen=True)
class ModeSpec:
    name: str
    features: str
    rustflags: str
    pinned: bool
    cached: bool
    rustcrypto: bool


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
    return {
        "os": platform.platform(),
        "arch": platform.machine(),
        "cpu_model": model,
        "cpus": os.cpu_count() or 1,
        "isa": isa,
        "rustc": rustc_line,
        "taskset": shutil.which("taskset") is not None,
    }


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
    combined_flags = " ".join(part for part in (base_flags, rustflags) if part).strip()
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
    use_taskset: bool,
    verify_peer: bool,
) -> list[tuple[str, str, int, int]]:
    cmd: list[str] = []
    if mode.pinned and use_taskset:
        cmd.extend(["taskset", "-c", "0"])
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
            "verdict": "inconclusive",
        }
    boots = sorted(
        (statistics.median(rng.choices(ratios, k=k)) - 1.0) * 100.0
        for _ in range(resamples)
    )
    ci_lo = percentile(boots, 0.025)
    ci_hi = percentile(boots, 0.975)

    if ci_hi < -NOISE_BAND_PCT:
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
    tag = {"faster": "FASTER", "slower": "SLOWER", "same": "same"}[verdict]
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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=("fast", "full"), default="fast")
    parser.add_argument("--family", choices=("all", "sha2", "shake"), default="all")
    parser.add_argument("--sets", default=None, help="Comma-separated parameter sets override")
    parser.add_argument("--rounds", type=int, default=None, help="Measured rounds (default: 7 fast, 9 full)")
    parser.add_argument("--msg-bytes", type=int, default=32)
    parser.add_argument("--base-ref", default=None, help="Git ref/SHA to run paired comparison against")
    parser.add_argument("--include-native", action="store_true", help="Also bench -C target-cpu=native")
    parser.add_argument("--modes", default=None, help="Comma-separated subset of modes to run")
    parser.add_argument("--out-dir", type=Path, default=None)
    parser.add_argument("--summary-out", type=Path, default=None)
    parser.add_argument(
        "--fail-on-regression-pct",
        type=float,
        default=None,
        help="Optional gate: fail if any paired 95%% CI lower bound exceeds this slowdown percentage",
    )
    args = parser.parse_args()

    rounds = args.rounds if args.rounds is not None else (7 if args.profile == "fast" else 9)
    if rounds < 1 or rounds > 250:
        raise ValueError("--rounds must be between 1 and 250")

    sets = resolve_sets(args.profile, args.family, args.sets)
    modes = default_modes(args.include_native)
    if args.modes:
        wanted = {m.strip() for m in args.modes.split(",") if m.strip()}
        modes = [m for m in modes if m.name in wanted]
        if not modes:
            raise ValueError(f"No valid modes matched --modes={args.modes}")

    host = collect_host_info()
    use_taskset = bool(host["taskset"])
    head_sha = subprocess.check_output(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT, text=True).strip()
    base_sha: str | None = None
    base_note: str | None = None

    with tempfile.TemporaryDirectory(prefix="slhdsa-x86-bench-") as tmp:
        tmp_path = Path(tmp)
        head_target = Path(os.environ.get("BENCH_HEAD_TARGET_DIR", str(ROOT / "rust" / "target")))
        print(f"[bench-x86] building HEAD ({head_sha}) modes={[m.name for m in modes]}", file=sys.stderr)
        head_bins = build_all_modes(ROOT, modes, head_target / "ci-bench-head")

        dispatch_info: dict[str, object] = {}
        for m in modes:
            if not m.rustcrypto:
                info = probe_binary_info(head_bins[m.name])
                if info:
                    dispatch_info[m.name] = info

        base_bins: dict[str, Path] | None = None
        base_wt: Path | None = None
        if args.base_ref:
            base_full_sha, base_sha = resolve_git_ref(args.base_ref)
            try:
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
                cand_base_bins = build_all_modes(base_wt, modes, head_target / "ci-bench-base")
                first_mode = modes[0].name
                if probe_binary_info(cand_base_bins[first_mode]) is None:
                    base_note = (
                        f"Base commit `{base_sha}` predates `--sets`/`--cached` flags in "
                        "`rust/benches/platforms.rs`; reporting HEAD-only metrics until merged."
                    )
                    print(f"[bench-x86] {base_note}", file=sys.stderr)
                else:
                    base_bins = cand_base_bins
            except subprocess.CalledProcessError as exc:
                base_note = f"Skipped base comparison against `{args.base_ref}`: {exc.stderr or exc}"
                print(f"[bench-x86] {base_note}", file=sys.stderr)

        samples: dict[str, dict[str, dict[str, dict[str, dict[int, int]]]]] = {
            "head": defaultdict(lambda: defaultdict(lambda: defaultdict(dict))),
            "base": defaultdict(lambda: defaultdict(lambda: defaultdict(dict))),
        }
        raw_rows: list[dict[str, object]] = []

        try:
            for r in range(0, rounds + 1):
                revs = ["head"]
                if base_bins is not None:
                    revs = ["base", "head"] if (r % 2 == 1) else ["head", "base"]

                for i in range(len(modes)):
                    mode = modes[(i + r) % len(modes)]
                    for rev in revs:
                        exe = head_bins[mode.name] if rev == "head" else base_bins[mode.name]
                        rows = run_sample(
                            exe,
                            mode,
                            r,
                            args.msg_bytes,
                            sets,
                            use_taskset,
                            verify_peer=(rev == "head"),
                        )
                        for set_name, op, round_num, ns in rows:
                            if r > 0:
                                samples[rev][mode.name][set_name][op][round_num] = ns
                            raw_rows.append(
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

    summary: dict[str, dict[str, dict[str, dict[str, object]]]] = {}
    paired: dict[str, dict[str, dict[str, dict[str, object]]]] = {}
    regressions: list[tuple[str, str, str, dict[str, object]]] = []
    improvements: list[tuple[str, str, str, dict[str, object]]] = []

    for mode in modes:
        m = mode.name
        summary[m] = {}
        paired[m] = {}
        for s in sets:
            ops = sorted(samples["head"][m][s].keys())
            if not ops:
                continue
            summary[m][s] = {}
            paired[m][s] = {}
            for op in ops:
                head_r = samples["head"][m][s][op]
                summary[m][s][op] = summarize_samples(list(head_r.values()))
                if base_bins is not None and op in samples["base"][m][s]:
                    delta = paired_delta_stats(samples["base"][m][s][op], head_r)
                    if delta is not None:
                        paired[m][s][op] = delta
                        if not mode.rustcrypto:
                            if delta["verdict"] == "slower":
                                regressions.append((m, s, op, delta))
                            elif delta["verdict"] == "faster":
                                improvements.append((m, s, op, delta))

    isa_on = [k for k, v in host["isa"].items() if v]
    lines: list[str] = []
    lines.append(f"## x86_64 Benchmarks (`{head_sha}`, profile `{args.profile}`, {rounds} paired rounds, {args.msg_bytes}B msg)")
    lines.append("")
    lines.append(
        f"- **Host:** `{host['cpu_model']}` ({host['cpus']} vCPUs, `{host['arch']}`, "
        f"ISA: `{', '.join(isa_on) or 'none'}`, `taskset -c 0`: `{use_taskset}`)"
    )
    lines.append(f"- **Toolchain:** `{host['rustc']}`")
    if dispatch_info:
        parts = []
        for mname, info in dispatch_info.items():
            feats = [f for f in ("hw_sha2", "platform_sha2", "parallel") if info.get(f)] or ["portable"]
            parts.append(
                f"`{mname}` (features={'+'.join(feats)}, workers={info.get('workers')})"
            )
        lines.append(f"- **Runtime dispatch:** {'; '.join(parts)}")
    if base_bins is not None and base_sha:
        lines.append(
            f"- **Comparison:** paired interleaved `head ({head_sha})` vs `base ({base_sha})` "
            f"(+-{NOISE_BAND_PCT:.0f}% noise band, 95% paired bootstrap CI)"
        )
    elif base_note:
        lines.append(f"- **Comparison:** {base_note}")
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
        elif rounds < MIN_CI_ROUNDS:
            lines.append(
                f"### Paired Changes: inconclusive ({rounds} round(s); need >= {MIN_CI_ROUNDS} for 95% CI)"
            )
            lines.append("")
        else:
            lines.append("### Paired Changes: none outside +-2% noise band")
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
        for op in ("keygen", "sign", "verify"):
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
            for op in ("keygen_cached", "sign_cached", "sign_cached_d2"):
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
        args.out_dir.mkdir(parents=True, exist_ok=True)
        (args.out_dir / "summary.md").write_text(md, encoding="utf-8")
        with (args.out_dir / "samples.csv").open("w", newline="", encoding="utf-8") as fh:
            fieldnames = ["rev", "sha", "msg_bytes", "mode", "set", "op", "round", "warmup", "ns_per_op"]
            w = csv.DictWriter(fh, fieldnames=fieldnames)
            w.writeheader()
            w.writerows(raw_rows)
        payload = {
            "host": host,
            "head_sha": head_sha,
            "base_sha": base_sha,
            "profile": args.profile,
            "rounds": rounds,
            "msg_bytes": args.msg_bytes,
            "sets": list(sets),
            "dispatch": dispatch_info,
            "summary": summary,
            "paired": paired,
        }
        (args.out_dir / "results.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    if args.fail_on_regression_pct is not None:
        thresh = args.fail_on_regression_pct
        breaches = [r for r in regressions if float(r[3]["ci_lo_pct"]) > thresh]
        if breaches:
            print(f"[bench-x86] FAIL: {len(breaches)} regression(s) exceeded +{thresh:.1f}% CI bound", file=sys.stderr)
            return 2

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
