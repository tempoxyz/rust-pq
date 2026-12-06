#!/usr/bin/env python3
"""Regenerate lean-hw/Platformadapter/KatProgram.lean from a fresh translation.

`scripts/check-platform-facade.py` requires every declaration of the KAT
wrappers' translation (`SigningKey::slh_keygen_internal`, `slh_sign_internal`,
`VerifyingKey::slh_verify_internal`) to appear verbatim in KatProgram.lean.
This script extracts them the same way and rewrites the file's body, keeping
its header (imports and namespace) and closing `end`. Run it after changing
those functions or the `Core` trait, then rebuild Platformadapter.Kat.

    scripts/regen-kat-program.py [--target TRIPLE]
"""
import argparse
from pathlib import Path
import runpy
import tempfile

facade = runpy.run_path(str(Path(__file__).with_name("check-platform-facade.py")))
common = facade["common"]
LEAN = facade["LEAN"]
PROGRAM = LEAN / "Platformadapter/KatProgram.lean"
ROOTS = ("crate::signing_key::SigningKey::slh_keygen_internal",
         "crate::signing_key::SigningKey::slh_sign_internal",
         "crate::verifying_key::VerifyingKey::slh_verify_internal")
CUTS = ("crate::multipart::join", "slhdsa::params::Params")
NAMESPACE = "slh_dsa.Kat"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--target", default=facade["TARGETS"][0])
    args = ap.parse_args()

    text = PROGRAM.read_text()
    marker = f"namespace {NAMESPACE}\n"
    header = text[:text.index(marker) + len(marker)]
    if not text.rstrip().endswith(f"end {NAMESPACE}"):
        raise ValueError(f"{PROGRAM} does not end with `end {NAMESPACE}`")

    with tempfile.TemporaryDirectory() as tmp:
        kat = facade["extract"]("compat", args.target, "Kat", Path(tmp), ROOTS, CUTS,
                               features=facade["COMPAT_FEATURES"])
        # Keep each declaration with its Aeneas doc comment, in Aeneas's order.
        body = common["body"](kat / "Funs.lean", "slh_dsa")
    PROGRAM.write_text(header + body.strip("\n") + f"\n\nend {NAMESPACE}\n")
    count = sum(1 for _ in common["declarations"](body))
    print(f"wrote {PROGRAM.relative_to(LEAN.parent)}: {count} declarations ({args.target})")


if __name__ == "__main__":
    main()
