#!/usr/bin/env python3
"""Emit the *whole* load image for the process proofs. No disassembler.

All runtime program headers must match, including the load addresses, flags,
entry point and BSS extent. The non-runtime section directory offset may vary
with Rust's pathname-dependent symbol strings. Its actual value is a loader
parameter. The Lean program reuses the six segments from Code.lean verbatim.
"""
import os
import struct
import sys
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from elfinfo import load_elf  # noqa: E402
from emit_lean import lean_list  # noqa: E402


def headers(data):
    if data[:16] != b'\x7fELF\x02\x01\x01' + bytes(9):
        raise ValueError('not the pinned ELF64 LSB image')
    typ, mach, ver, entry, phoff, _, flags, hs, psz, pn, ss, sn, si = struct.unpack_from(
        '<HHIQQQIHHHHHH', data, 16)
    if (typ, mach, ver, entry, phoff, flags, hs, psz, pn, ss, sn, si) != (
            2, 62, 1, 0x2044f0, 64, 0, 64, 56, 8, 64, 12, 10):
        raise ValueError('unexpected ELF header or entry point')
    actual = [struct.unpack_from('<IIQQQQQQ', data, phoff + i * psz) for i in range(pn)]
    expected = [
        (6, 4, 64, 0x200040, 0x1c0, 0x1c0, 8),
        (1, 4, 0, 0x200000, 0x34ec, 0x34ec, 0x1000),
        (1, 5, 0x34f0, 0x2044f0, 0x228ad, 0x228ad, 0x1000),
        (1, 6, 0x25da0, 0x227da0, 16, 0x260, 0x1000),
        (1, 6, 0x25db0, 0x228db0, 0, 0x1100008, 0x1000),
        (0x6474e552, 4, 0x25da0, 0x227da0, 16, 0x260, 1),
        (0x6474e550, 4, 0xbe0, 0x200be0, 0x4dc, 0x4dc, 4),
        (0x6474e551, 6, 0, 0, 0, 0, 0),
    ]
    if actual != [(t, f, o, v, v, n, m, a) for t, f, o, v, n, m, a in expected]:
        raise ValueError('unexpected program headers')
    if len(data) < 0x25db0:
        raise ValueError('short load image')
    return entry


def packed(bs):
    """Hex numerals are compact; Janus still fetches and decodes the exact bytes."""
    k = 512
    chunks = [bs[i:i+k] for i in range(0, len(bs), k)]
    return '(List.flatten [\n    ' + ',\n    '.join(
        f'octets {len(c)} 0x{c[::-1].hex()}' for c in chunks) + '])'


def emit(elf):
    info = load_elf(elf)
    data = info['data']
    entry = headers(data)
    end = entry + 0x228ad

    def code(a, b):
        if not entry <= a < b <= end:
            raise ValueError('outside RX mapping')
        return data[a - 0x1000 - 0x200000:b - 0x1000 - 0x200000]

    # A segment boundary must not split an instruction. These delimit whole
    # basic blocks; the six primitive ranges are taken from the ELF symbols.
    main = [('start', entry, 0x20458d), ('errors', 0x204ac1, 0x204af9),
            ('write', 0x205900, 0x205954)]
    spans = [(a, b) for _, a, b in main]
    for fn in info['funcs']:
        a, n = fn['addr'], fn['size']
        if n <= 0 or code(a, a+n) != fn['code']:
            raise ValueError('primitive outside the linked text')
        spans.append((a, a+n))
    extra = []
    current = entry
    for a, b in sorted(spans):
        if a < current:
            raise ValueError('overlap')
        if current < a:
            extra.append((current, a))
        current = b
    if current < end:
        extra.append((current, end))
    if sum(b-a for a, b in spans + extra) != end-entry:
        raise ValueError('hole in executable bytes')
    # Janus fetches up to a segment boundary. Cut only between instructions.
    # Descending addresses let a concrete fetch skip the higher intervals
    # before evaluating their lengths. Emit bounded lists of literal bytes
    # for every hot path: computing the length of an 84 KiB packed list
    # inside the kernel for every fetch can dominate symbolic execution.
    # Cuts are fixed instruction boundaries in this pinned image. No
    # disassembler or function contract is used for a fetch.
    cuts = [
        0x204af9, 0x205040, 0x2054e4, 0x205784, 0x205aa0, 0x205b90, 0x205c30, 0x206108,
        0x2065d9, 0x206aaa, 0x206f82, 0x207451, 0x207880, 0x207d56, 0x2081c0, 0x208696,
        0x208990, 0x208a00, 0x208ed5, 0x2093a9, 0x2097d0, 0x209ca5, 0x20a17d, 0x20a480,
        0x20a930, 0x20ac70, 0x20b0e0, 0x20b600, 0x20bad3, 0x20bfab, 0x20c370, 0x20c4b8,
        0x20c990, 0x20ce64, 0x20d335, 0x20d80c, 0x20dce1, 0x20e240, 0x20e630, 0x20eab0,
        0x20ef86, 0x20f457, 0x20f928, 0x20fdf0, 0x2102c5, 0x210799, 0x210c70, 0x211147,
        0x211600, 0x211a80, 0x211ef0, 0x2123c6, 0x2127d0, 0x212ca6, 0x213178, 0x213649,
        0x213b21, 0x213ff7, 0x2144c4, 0x2148f0, 0x214cd0, 0x215150, 0x215622, 0x215afa,
        0x215fd2, 0x2164d0, 0x2169a5, 0x216e7a, 0x217350, 0x217670, 0x217a70, 0x217f47,
        0x218240, 0x218714, 0x218b30, 0x219030, 0x219502, 0x2199d3, 0x219ea6, 0x21a9e0,
        0x21acf0, 0x21ae90, 0x21b365, 0x21b839, 0x21ba50, 0x21bb40, 0x21c016, 0x21c200,
        0x21c3e0, 0x21c600, 0x21caa7, 0x21cf7e, 0x21d456, 0x21d92c, 0x21de04, 0x21e2a0,
        0x21e420, 0x21e8f7, 0x21edc5, 0x21f1b0, 0x21f2a0, 0x21f778, 0x21fa20, 0x21fc00,
        0x21fe00, 0x2203b0, 0x220886, 0x220d5b, 0x221233, 0x22170a, 0x221bd0, 0x221d50,
        0x222223, 0x2226fb, 0x222a70, 0x222b60, 0x223038, 0x2232d0, 0x2234b0, 0x2236b0,
        0x223c00, 0x223c90, 0x223d60, 0x223e30, 0x223e60, 0x223fb0, 0x224100, 0x224250,
        0x2246b0, 0x224b87, 0x22505a, 0x225520, 0x2259f8, 0x225ecf, 0x226300, 0x2267d7,
        0x226aa0,
    ]
    pieces = []
    for a, b in extra:
        edges = [a] + [c for c in cuts if a < c < b] + [b]
        pieces.extend(zip(edges, edges[1:]))
    if (any(b-a > 1600 or b <= a for a, b in pieces)
            or b''.join(code(a, b) for a, b in sorted(pieces + spans)) != code(entry, end)):
        raise ValueError('inconsistent RX partition')
    extra = sorted(pieces, reverse=True)
    src = f'''/-
Generated by gen/emit_image.py. File-backed PT_LOAD bytes at their linked
addresses, including the portions not reached by the current proofs.
-/
import HarnessX86.Code

namespace HarnessX86.Process
open Janus.Amd64

def entry : Nat := {entry:#x}

def octets (n value : Nat) : List Nat :=
  (List.range n).map fun i => (value >>> (8 * i)) % 256

def header (shoff : BitVec 64) : List Nat :=
  {lean_list(data[:40])} ++ octets 8 shoff.toNat ++
  {lean_list(data[48:0x200])}

def jumps : List Nat := {lean_list(data[0x200:0x260])}

def roTail : List Nat := {packed(data[0x260:0x34ec])}

def got : List Nat := {lean_list(data[0x25da0:0x25db0])}

'''
    for name, a, b in main:
        src += f'def {name}Bytes : List Nat := {lean_list(code(a, b))}\n\n'
    src += 'def front : Program := program.link [\n  ' + ',\n  '.join(
        f'⟨"{name}", {a:#x}, {name}Bytes⟩' for name, a, b in main) + ']\n\n'
    for a, b in extra:
        src += f'def text_{a:x} : List Nat := {lean_list(code(a, b))}\n\n'
    src += 'def rest : List Segment := [\n  ' + ',\n  '.join(
        f'⟨".text+{a-entry:#x}", {a:#x}, text_{a:x}⟩' for a, b in extra) + ']\n\n'
    src += '''/-- The full RX mapping. There are no imports, stubs or external calls. -/
def image : Program := front.link rest

end HarnessX86.Process
'''
    return src


if __name__ == '__main__':
    Path(sys.argv[2]).write_text(emit(sys.argv[1]))
