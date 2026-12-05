#!/usr/bin/env python3
"""Deterministic binary disassembly constant-time gate for slhdsa and slhdsa-compat.

Builds release rlibs for each feature configuration and inspects the emitted
machine code (x86_64 or aarch64) to fail CI on:
  1. Any call to memcmp or bcmp.
  2. Any hardware integer division (div/idiv on x86_64, udiv/sdiv on aarch64)
     outside the allowlisted public thread-pool chunking arithmetic in parallel.
  3. Any conditional branch inside any of the 12 secret_keys_equal functions.
"""

from __future__ import annotations

import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CARGO = os.environ.get("CARGO", "cargo")

X86_DIV = {"div", "idiv", "divb", "divw", "divl", "divq", "idivb", "idivw", "idivl", "idivq"}
ARM_DIV = {"udiv", "sdiv"}

X86_COND_BRANCH = {
    "ja", "jae", "jb", "jbe", "jc", "je", "jg", "jge", "jl", "jle",
    "jna", "jnae", "jnb", "jnbe", "jnc", "jne", "jng", "jnge", "jnl", "jnle",
    "jno", "jnp", "jns", "jnz", "jo", "jp", "jpe", "jpo", "js", "jz",
    "jcxz", "jecxz", "jrcxz",
}

PARALLEL_DIV_ALLOWLIST = (
    "slhdsa::cache::sha2_ops::build_leaves_parallel",
    "slhdsa::cache::shake_ops::build_leaves_parallel",
    "slhdsa::cache::sha2_ops::build_xmss_tree",
    "slhdsa::cache::shake_ops::build_xmss_tree",
)
MAX_DIVS_PER_PARALLEL_FN = 4
MAX_PARALLEL_ALLOWED_DIVS = 24

COMPAT_PROBE_PREFIX = "probe_compat_signing_key_eq_"
EXPECTED_COMPAT_PROBES = 12


FORBIDDEN_CALL_RE = re.compile(r"(?<![A-Za-z0-9_])_?(memcmp|bcmp)(?![A-Za-z0-9_])")


def find_objdump() -> list[str]:
    for cand in ("llvm-objdump", "llvm-objdump-22", "llvm-objdump-21", "llvm-objdump-20", "llvm-objdump-19", "llvm-objdump-18"):
        if shutil.which(cand):
            return [cand, "-dr", "--demangle", "--no-show-raw-insn"]
    if shutil.which("objdump"):
        return ["objdump", "-dr", "-C", "--no-show-raw-insn"]
    raise RuntimeError("neither llvm-objdump nor objdump found in PATH")


def is_div(arch: str, mnem: str) -> bool:
    if arch in ("x86_64", "amd64"):
        return mnem in X86_DIV
    return mnem in ARM_DIV


def is_cond_branch(arch: str, mnem: str) -> bool:
    if arch in ("x86_64", "amd64"):
        return mnem in X86_COND_BRANCH
    return mnem.startswith("b.") or mnem in {"cbz", "cbnz", "tbz", "tbnz"}


def build_rlib(crate_dir: Path, rlib_name: str, features: list[str], target_dir: Path) -> Path:
    cmd = [CARGO, "build", "--release", "--locked", "--target-dir", str(target_dir)]
    if features:
        cmd.extend(["--features", ",".join(features)])
    subprocess.run(cmd, cwd=crate_dir, check=True)
    rlib = target_dir / "release" / rlib_name
    if not rlib.exists():
        raise FileNotFoundError(f"expected rlib not found: {rlib}")
    return rlib


def build_bin(crate_dir: Path, bin_name: str, features: list[str], target_dir: Path) -> Path:
    cmd = [CARGO, "build", "--release", "--locked", "--bin", bin_name, "--target-dir", str(target_dir)]
    if features:
        cmd.extend(["--features", ",".join(features)])
    subprocess.run(cmd, cwd=crate_dir, check=True)
    binary = target_dir / "release" / bin_name
    if not binary.exists():
        raise FileNotFoundError(f"expected binary not found: {binary}")
    return binary


def audit_rlib(label: str, rlib: Path, objdump_cmd: list[str], arch: str, allow_parallel_div: bool) -> list[str]:
    out = subprocess.check_output([*objdump_cmd, str(rlib)], text=True, errors="replace")
    cur_fn: str | None = None
    total_fns = 0
    total_insns = 0
    total_relocs = 0
    failures: list[str] = []
    eq_fns_seen: set[str] = set()
    allowed_divs = 0
    allowed_divs_by_fn: dict[str, int] = {}

    for line in out.splitlines():
        if line.endswith(">:") and " <" in line:
            cur_fn = line.split(" <", 1)[1][:-2]
            total_fns += 1
            if "secret_keys_equal" in cur_fn:
                eq_fns_seen.add(cur_fn)
            continue
        if not cur_fn:
            continue
        s = line.lstrip()
        if not s or ":" not in s:
            continue
        addr, rest = s.split(":", 1)
        try:
            int(addr, 16)
        except ValueError:
            continue
        insn = rest.strip()
        if not insn:
            continue
        if insn.startswith("R_"):
            total_relocs += 1
            if FORBIDDEN_CALL_RE.search(insn):
                failures.append(f"[{label}] forbidden memcmp/bcmp relocation in {cur_fn}: {insn}")
            continue

        total_insns += 1
        mnem = insn.split()[0].lower()

        if FORBIDDEN_CALL_RE.search(insn):
            failures.append(f"[{label}] forbidden memcmp/bcmp in {cur_fn}: {insn}")

        if is_div(arch, mnem):
            if (
                allow_parallel_div
                and "{{closure}}" not in cur_fn
                and any(p in cur_fn for p in PARALLEL_DIV_ALLOWLIST)
            ):
                allowed_divs += 1
                allowed_divs_by_fn[cur_fn] = allowed_divs_by_fn.get(cur_fn, 0) + 1
            else:
                failures.append(f"[{label}] forbidden integer division in {cur_fn}: {insn}")

        if "secret_keys_equal" in cur_fn and is_cond_branch(arch, mnem):
            failures.append(f"[{label}] conditional branch in {cur_fn}: {insn}")

    if total_relocs == 0:
        failures.append(f"[{label}] expected ELF relocations in objdump -dr output, found 0")

    if allow_parallel_div and allowed_divs > MAX_PARALLEL_ALLOWED_DIVS:
        failures.append(
            f"[{label}] allowed parallel divisions ({allowed_divs}) exceeded cap ({MAX_PARALLEL_ALLOWED_DIVS})"
        )
    if allow_parallel_div:
        for fn_name, count in sorted(allowed_divs_by_fn.items()):
            if count > MAX_DIVS_PER_PARALLEL_FN:
                failures.append(
                    f"[{label}] allowed parallel divisions in {fn_name} ({count}) exceeded per-function cap ({MAX_DIVS_PER_PARALLEL_FN})"
                )

    if "slhdsa-" in label and len(eq_fns_seen) < 3:
        failures.append(f"[{label}] expected >=3 secret_keys_equal symbols, found {len(eq_fns_seen)}")

    print(
        f"[disasm-gate] {label}: {total_fns} fns, {total_insns} insns, {total_relocs} relocs, "
        f"secret_keys_equal={len(eq_fns_seen)}, allowed_parallel_divs={allowed_divs}, "
        f"failures={len(failures)}"
    )
    return failures


def audit_compat_eq_probe(label: str, binary: Path, objdump_cmd: list[str], arch: str) -> list[str]:
    # Resolve all 12 probe symbols via the symbol table first so merged
    # identical-code aliases (for equal key sizes 64/96/128 bytes) are all
    # accounted for and their exact machine-code blocks are audited.
    sym_out = subprocess.check_output([objdump_cmd[0], "-t", str(binary)], text=True, errors="replace")
    probe_addrs: dict[str, int] = {}
    for line in sym_out.splitlines():
        parts = line.split()
        if not parts:
            continue
        name = parts[-1]
        if name.startswith(COMPAT_PROBE_PREFIX):
            try:
                probe_addrs[name] = int(parts[0], 16)
            except ValueError:
                continue

    target_addrs = set(probe_addrs.values())
    cmd = [arg.replace("-dr", "-d") for arg in objdump_cmd]
    out = subprocess.check_output([*cmd, str(binary)], text=True, errors="replace")
    funcs: dict[int, tuple[str, list[str]]] = {}
    cur_addr: int | None = None
    cur_insns: list[str] = []

    for line in out.splitlines():
        if line.endswith(">:") and " <" in line:
            addr_str, rest = line.split(" <", 1)
            fn_name = rest[:-2]
            try:
                cur_addr = int(addr_str.strip(), 16)
            except ValueError:
                cur_addr = None
                continue
            cur_insns = []
            funcs[cur_addr] = (fn_name, cur_insns)
            continue
        if cur_addr is None:
            continue
        s = line.lstrip()
        if not s or ":" not in s:
            continue
        addr, rest = s.split(":", 1)
        try:
            int(addr, 16)
        except ValueError:
            continue
        insn = rest.strip()
        if insn:
            cur_insns.append(insn)

    seeds: list[int] = []
    for fn_addr, (fn_name, _) in funcs.items():
        is_probe = fn_name.startswith(COMPAT_PROBE_PREFIX) or fn_addr in target_addrs
        is_compat_eq = (
            "SigningKey" in fn_name
            and "PartialEq" in fn_name
            and "::eq" in fn_name
        )
        if is_probe or is_compat_eq:
            seeds.append(fn_addr)

    direct_call_mnems = {"call", "callq", "jmp", "jmpq"} if arch in ("x86_64", "amd64") else {"bl", "b"}
    indirect_only_mnems = set() if arch in ("x86_64", "amd64") else {"blr", "br", "blraa", "blrab", "blraaz", "blrabz", "braa", "brab", "braaz", "brabz"}
    branch_target_re = re.compile(r"\b(?:0x)?([0-9a-fA-F]+)\s+<[^>]+>")

    visited: set[int] = set()
    queue = list(seeds)
    inspected_insns = 0
    failures: list[str] = []

    while queue:
        fn_addr = queue.pop(0)
        if fn_addr in visited or fn_addr not in funcs:
            continue
        visited.add(fn_addr)
        cur_fn, insns = funcs[fn_addr]
        for insn in insns:
            inspected_insns += 1
            tokens = insn.split()
            mnem = tokens[1].lower() if tokens[0].lower() in ("notrack", "rep", "repz", "repnz", "bnd") and len(tokens) > 1 else tokens[0].lower()

            if FORBIDDEN_CALL_RE.search(insn):
                failures.append(f"[{label}] forbidden memcmp/bcmp in {cur_fn}: {insn}")
            if is_div(arch, mnem):
                failures.append(f"[{label}] forbidden integer division in {cur_fn}: {insn}")
            if is_cond_branch(arch, mnem):
                failures.append(f"[{label}] conditional branch in {cur_fn}: {insn}")

            if mnem in indirect_only_mnems:
                failures.append(f"[{label}] indirect call/jump in {cur_fn}: {insn}")
            elif mnem in direct_call_mnems:
                m = branch_target_re.search(insn)
                if m:
                    callee_addr = int(m.group(1), 16)
                    if callee_addr in funcs:
                        if callee_addr not in visited:
                            queue.append(callee_addr)
                    else:
                        failures.append(f"[{label}] unresolved call/jump target in {cur_fn}: {insn}")
                else:
                    failures.append(f"[{label}] indirect or unannotated call/jump in {cur_fn}: {insn}")

    audited_addrs = target_addrs & visited
    if len(probe_addrs) != EXPECTED_COMPAT_PROBES:
        failures.append(
            f"[{label}] expected {EXPECTED_COMPAT_PROBES} {COMPAT_PROBE_PREFIX}* symbols, found {len(probe_addrs)}"
        )
    if audited_addrs != target_addrs:
        failures.append(
            f"[{label}] audited {len(audited_addrs)}/{len(target_addrs)} compat probe code blocks"
        )
    if inspected_insns == 0:
        failures.append(f"[{label}] compat probe audit inspected 0 instructions")

    print(
        f"[disasm-gate] {label}: compat_eq_probes={len(probe_addrs)} "
        f"({len(audited_addrs)} distinct code blocks), "
        f"inspected_insns={inspected_insns}, failures={len(failures)}"
    )
    return failures


def main() -> int:
    arch = platform.machine().lower()
    objdump_cmd = find_objdump()
    print(f"[disasm-gate] arch={arch} tool={' '.join(objdump_cmd)}")

    targets = [
        ("slhdsa-default", ROOT / "rust", "libslhdsa.rlib", [], False),
        ("slhdsa-hw-sha2", ROOT / "rust", "libslhdsa.rlib", ["hw-sha2"], False),
        ("slhdsa-platform-sha2", ROOT / "rust", "libslhdsa.rlib", ["platform-sha2"], False),
        ("slhdsa-parallel", ROOT / "rust", "libslhdsa.rlib", ["parallel"], True),
        ("compat-platform-sha2", ROOT / "compat", "libslh_dsa.rlib", ["platform-sha2"], False),
    ]

    all_failures: list[str] = []
    with tempfile.TemporaryDirectory(prefix="slhdsa-disasm-") as tmp:
        tmp_path = Path(tmp)
        for label, crate_dir, rlib_name, features, allow_par_div in targets:
            rlib = build_rlib(crate_dir, rlib_name, features, tmp_path / label)
            all_failures.extend(audit_rlib(label, rlib, objdump_cmd, arch, allow_par_div))

        probe_bin = build_bin(
            ROOT / "ct-evidence/ci-ct",
            "compat_eq_probe",
            ["platform-sha2"],
            tmp_path / "compat-eq-probe",
        )
        all_failures.extend(audit_compat_eq_probe("compat-eq-probe", probe_bin, objdump_cmd, arch))

    if all_failures:
        print("FAILURES:", file=sys.stderr)
        for msg in all_failures:
            print("  -", msg, file=sys.stderr)
        return 1

    print("[disasm-gate] ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
