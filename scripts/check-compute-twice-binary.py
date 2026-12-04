#!/usr/bin/env python3
"""Check that the compiled checked signers still compute the signature twice.

The Lean proofs show that `util::compute_twice` calls its signer as run 0 and run 1, but they
are about the translated source. This script looks at the optimised machine code: it builds the
`checked` test binary in release mode, disassembles `slh::slh_sign_internal_checked` and
`shake::slh::slh_sign_internal_checked` (instantiated at N = 16 by the tests), and fails unless
each makes exactly two direct calls to its family's `slh_sign_internal`.
"""
import json
import pathlib
import re
import subprocess
import sys

root = pathlib.Path(__file__).resolve().parent.parent / "rust"
build = subprocess.run(
    ["cargo", "test", "--release", "--no-run", "--test", "checked", "--message-format=json"],
    cwd=root, check=True, capture_output=True, text=True)
exe = [json.loads(l)["executable"] for l in build.stdout.splitlines()
       if l.startswith("{") and json.loads(l).get("executable")][-1]
asm = subprocess.run(["objdump", "-d", "--no-show-raw-insn", exe],
                     check=True, capture_output=True, text=True).stdout

functions = {}
name = None
for line in asm.splitlines():
    header = re.match(r"^[0-9a-f]+ <(.*)>:$", line)
    if header:
        name = header.group(1)
        functions[name] = []
    elif name is not None:
        functions[name].append(line)

ok = True
for family, mangled in [("sha2", "6slhdsa3slh"), ("shake", "6slhdsa5shake3slh")]:
    checked = [n for n in functions if f"{mangled}25slh_sign_internal_checked" in n and "closure" not in n]
    if len(checked) != 1:
        print(f"{family}: expected one slh_sign_internal_checked, found {checked}")
        ok = False
        continue
    calls = [l for l in functions[checked[0]]
             if re.search(r"\b(bl|call[q]?)\b", l) and f"{mangled}17slh_sign_internal" in l]
    print(f"{family}: {len(calls)} calls to slh_sign_internal")
    ok &= len(calls) == 2
sys.exit(0 if ok else 1)
