#!/usr/bin/env python3
"""Compare the production partial-lane permutation dispatch with its checked host models."""
import argparse
from pathlib import Path
import re
import runpy
import tempfile

shared = runpy.run_path(str(Path(__file__).with_name("check-cache-construction.py")))
facade, decls, lean = shared["facade"], shared["decls"], shared["lean"]
module = "Cachepath.NativeVerify.Active"
root = "crate::shake256::parallel::permute_active"
cuts = ["crate::shake256::parallel::" + item for item in ("permute", "sha3::permute_active", "neon::permute_active")]
cuts += ["crate::sha512::hw::arm::available", "crate::sha256::x86::avx512_available"]


def check(target, scratch):
    raw = facade["extract"]("rust", target, "Active", scratch, [root], cuts)
    available, active = decls(raw / "Funs.lean", "slhdsa")
    apple = target == "aarch64-apple-darwin"
    arm = "aarch64" in target
    width = 8 if apple or not arm else 3
    name = "Kldisp" if arm else "Kxdispatch"
    available = available.replace("shake256.parallel.available", "available")
    available = available.replace("sha256.x86.avx512_available", "GatherRust.sha256.x86.avx512_available")
    active = active.replace("shake256.parallel.available", "available")
    active = active.replace("def shake256.parallel.permute_active", "def active")
    if apple:
        active = active.replace("def active", "def active (sha3 : Bool)")
        active = active.replace("sha512.hw.arm.available", "ok sha3")
        for family, flag in (("sha3", "true"), ("neon", "false")):
            active = active.replace(f"shake256.parallel.{family}.permute_active words active",
                                    f"ok (AppleHybrid.packed ⟨min active.val 8,by omega⟩ {flag} words)")
        equation = "example (sha3 : Bool) : active sha3 = NativeVerify.appleActive sha3 := rfl"
    else:
        active = active.replace("shake256.parallel.permute words", name + ".machine.permute words")
        probe = name + "Rust.shake256.parallel.available"
        equation = f"example : active = NativeVerify.fullActive {name}.machine {probe} := rfl"
    header = f"import {module}\nopen Aeneas Aeneas.Std Result slhdsa\nnamespace Replay\nnoncomputable section"
    if f"Std.U64 {width}#usize" not in active:
        raise ValueError("unexpected target lane width")
    facade["run"](["lake", "env", "lean", "--stdin"], lean,
                  input="\n".join([header, available, active, equation, "end", "end Replay"]), text=True)
    print(f"{target}: identified the extracted dispatch by definitional equality", flush=True)


def check_words(target, scratch):
    roots = ["crate::shake::batch::seed_words", "crate::shake::batch::adrs_words",
             "crate::shake::fors_batch::word"]
    raw = facade["extract"]("rust", target, "Words", scratch, roots, [])
    base = (lean / "Shakebatch/Program.lean").read_text()
    program = (lean / "Cachepath/NativeVerify/WordsProgram.lean").read_text()
    for item in decls(raw / "Funs.lean", "slhdsa"):
        if item.startswith(("def shake.batch.word", "def shake.fors_batch.word")):
            if item.replace("shake.fors_batch.word", "shake.batch.word") not in base:
                raise ValueError(f"{target}: changed little-endian word load")
        else:
            item = item.replace("shake.batch.word", "ShakeBatch.shake.batch.word")
            for name in ("seed_words", "adrs_words"):
                item = item.replace("shake.batch." + name, name)
            item = item.replace("core.num.U32.swap_bytes", "ShakeBatch.core.num.U32.swap_bytes")
            item = item.replace("core.num.U64.swap_bytes", "swap64")
            if item not in program:
                raise ValueError(f"{target}: unmatched verifier word packing: {item}")
    print(f"{target}: matched seed and address packing and both byte loaders", flush=True)


def check_available(target, scratch):
    raw = facade["extract"]("rust", target, "Avail", scratch,
                            ["crate::shake::batch::available"], ["crate::shake256::parallel::available"])
    (avail,) = decls(raw / "Funs.lean", "slhdsa")
    avail = avail.replace("def shake.batch.available", "def actual").replace("shake256.parallel.available", "hardware")
    template = (raw / "FunsExternal_Template.lean").read_text()
    externals = set(re.findall(r"^axiom ([\w.]+)", template, re.M))
    if externals != {"shake256.parallel.available"}:
        raise ValueError(f"{target}: unexpected available cutpoints: {externals}")
    source = f"""import Shakebatch.Available
open Aeneas Aeneas.Std Result slhdsa
namespace Replay
variable (hardware : Result Bool)
{avail}
example : actual hardware = ShakeBatch.shake.batch.available hardware := rfl
end Replay"""
    facade["run"](["lake", "env", "lean", "--stdin"], lean, input=source, text=True)
    print(f"{target}: matched shake.batch.available by definitional equality", flush=True)


HOST_THEOREM = {
    "aarch64-apple-darwin": "apple",
    "aarch64-unknown-linux-gnu": "linux",
    "x86_64-unknown-linux-gnu": "x86",
    "x86_64-apple-darwin": "x86",
    "x86_64-pc-windows-msvc": "x86",
}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", action="append", choices=list(facade["NATIVE_VERIFY_TARGETS"]))
    parser.add_argument("--no-build", action="store_true", help="skip lake build (when modules are already built)")
    parser.add_argument("--bound", metavar="FILE", help="append verified `<Module> <target>` lines to FILE")
    args = parser.parse_args()
    targets = args.target or list(facade["NATIVE_VERIFY_TARGETS"])
    if not args.no_build:
        facade["run"](["lake", "build", module, "Cachepath.NativeVerify.Words", "Shakebatch.Available"], lean)
    for target in targets:
        with tempfile.TemporaryDirectory() as tmp:
            check(target, Path(tmp))
            check_words(target, Path(tmp))
            check_available(target, Path(tmp))
        if args.bound:
            with open(args.bound, "a") as out:
                for mod in ("Cachepath.NativeVerify.Active", "Cachepath.NativeVerify.WordsProgram",
                            "Shakebatch.Program", "Shakebatch.Available"):
                    out.write(f"{mod} {target}\n")
    host_theorems = list(dict.fromkeys("slhdsa.NativeVerify." + HOST_THEOREM[t] for t in targets))
    facade["audit_theorems"](module, host_theorems)
    facade["audit_theorems"]("Cachepath.NativeVerify.Words", ["slhdsa.NativeVerify.seed_spec", "slhdsa.NativeVerify.address_spec"])
    facade["audit_theorems"]("Shakebatch.Available", ["slhdsa.ShakeBatch.available_for_fips"])
