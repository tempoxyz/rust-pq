"""Pinned translations: compare a fresh extraction with the checked-in copy.

Checkers re-extract Rust functions and require the result to equal a Lean
file under lean/ or lean-hw/ byte for byte. After an intended source change,
run the checker with `PQ_REGEN=1`: the first target's extraction is written to
the pinned file, and every later target is still compared with it, so a
translation that differs between targets is still reported.

    PQ_REGEN=1 scripts/check-shake-segmented.py

Then rebuild the proofs that import the pinned file and review the diff.

`pin_decls` does the same for hand-assembled program files, which must contain
each freshly extracted declaration verbatim among their own definitions: under
`PQ_REGEN=1` it replaces the stale declaration of the same name.
"""
import os
import re
from pathlib import Path

REGEN = os.environ.get("PQ_REGEN") == "1"
_written = set()
_written_decls = set()


def pin(fresh, pinned, what):
    """Require `fresh` (text or bytes) to equal the file `pinned`, or write it under PQ_REGEN=1."""
    pinned = Path(pinned)
    data = fresh.encode() if isinstance(fresh, str) else fresh
    if REGEN and pinned not in _written:
        _written.add(pinned)
        if not pinned.exists() or pinned.read_bytes() != data:
            pinned.write_bytes(data)
            print(f"regenerated {pinned}", flush=True)
        return
    if not pinned.exists() or pinned.read_bytes() != data:
        raise ValueError(f"{what}: {pinned} differs from the fresh translation "
                         f"(after an intended source change, rerun with PQ_REGEN=1)")


_DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?(?:def|abbrev|theorem|structure|inductive|axiom)\s+(\S+)")


def _name(decl):
    match = _DECL.match(decl.strip())
    if match is None:
        raise ValueError(f"not a declaration: {decl.strip()[:80]!r}")
    return match.group(1)


def pin_decls(fresh, pinned, what):
    """Require every declaration in `fresh` to occur verbatim in the file `pinned`.

    Under PQ_REGEN=1, each missing one replaces the blank-line-separated block of the file
    that declares the same name (there must be exactly one)."""
    pinned = Path(pinned)
    text = pinned.read_text()
    missing = [d for d in fresh if d not in text]
    if not missing:
        return
    if not REGEN:
        names = ", ".join(_name(d) for d in missing)
        raise ValueError(f"{what}: {pinned} lacks the fresh translation of {names} "
                         f"(after an intended source change, rerun with PQ_REGEN=1)")
    blocks = text.split("\n\n")
    for decl in missing:
        name = _name(decl)
        key = (pinned, name)
        if key in _written_decls:
            raise ValueError(f"{what}: {pinned} declaration {name} differs between targets")
        _written_decls.add(key)
        # A block may open with lines of its own (`section`, `variable ...`) before the declaration.
        start = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?(?:def|abbrev|theorem|structure|inductive|axiom)\s+"
                           + re.escape(name) + r"(?=\s)", re.M)
        hits = [(i, m.start()) for i, block in enumerate(blocks) for m in [start.search(block)] if m]
        if len(hits) != 1:
            raise ValueError(f"{what}: {len(hits)} declarations of {name} in {pinned}")
        i, at = hits[0]
        blocks[i] = blocks[i][:at] + decl.strip()
    pinned.write_text("\n\n".join(blocks))
    print(f"regenerated {len(missing)} declarations in {pinned}", flush=True)
