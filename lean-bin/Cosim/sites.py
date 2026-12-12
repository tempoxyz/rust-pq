#!/usr/bin/env python3
"""Place every successful-path opcode between static A64 trap landing pads."""
import hashlib
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gen"))
from portable import COMPRESS, K, Image, require


def signed(x, bits):
    return x - ((x >> (bits - 1)) << bits)


def known_answers(image, asm, hdr):
    # Also execute the routines together. Keep every byte from entry through
    # K and the low 12 bits of each PC: BL and ADRP/ADD need no relocation.
    region = image.read(COMPRESS, K + 256 - COMPRESS)
    offset = image.data.index(region)
    require(image.data.count(region) == 1, "ambiguous compression region")
    asm += [".balign 4096", f".space {COMPRESS % 4096}", ".global compress_entry",
            ".type compress_entry, %function", "compress_entry:",
            f'.incbin "bin/slhdsa-harness.elf", {offset}, {len(region)}']
    hdr += ["struct answer { unsigned off, len; unsigned char bytes[384]; uint32_t digest[8]; };",
            "static const struct answer answers[] = {"]
    messages = [b"", b"abc"] + [bytes(range(n)) for n in
                               (1, 31, 55, 56, 57, 63, 64, 65, 119, 120, 127, 128, 129, 255)]
    for i, msg in enumerate(messages):
        # Test nonzero slice offsets (including unaligned blocks) and chaining.
        off = i % 16
        data = (b"\xa5" * off + msg + b"\x80" + bytes((55-len(msg)) % 64)
                + struct.pack(">Q", 8*len(msg)))
        ivals = struct.unpack(">8I", hashlib.sha256(msg).digest())
        payload = ", ".join(map(str, data))
        digest = ", ".join(f"0x{x:08x}" for x in ivals)
        hdr.append(f"  {{ {off}, {len(data)}, {{ {payload} }}, {{ {digest} }} }},")
    hdr.append("};")


def generate(out):
    asm = [".text", ".balign 4096"]
    hdr, sites = [], []
    image = Image()
    for addr, word in image.rows():
        sym = f"case_{addr:x}"
        base = index = -1
        if word & 0x0a000000 == 0x08000000:  # all Load/Store groups
            base = (word >> 5) & 31
            if word & 0xffe0fc00 == 0xb8606800:  # LDR W, [Xn, Xm]
                index = (word >> 16) & 31
                require(index != base and index < 31, "unsupported index alias")
        ret = int(word == 0xd65f03c0)
        delta = 3 if ret else 1
        if word >> 24 == 0x54:
            delta = signed((word >> 5) & 0x7ffff, 19)
        if word >> 26 == 0x25:
            delta = signed(word & 0x3ffffff, 26)
        require(0 < abs(delta) <= 256, f"unbounded branch for {sym}")
        asm += [f".rept {max(1,-delta)}", "brk #0x448", ".endr",
                f".global {sym}", sym + ":", f".inst 0x{word:08x}",
                f".rept {max(1,delta)}", "brk #0x448", ".endr"]
        hdr.append(f"extern const uint32_t {sym}[];")
        sites.append(f"  {{ {sym}, 0x{addr:x}, 0x{word:08x}, {base}, {index}, {ret} }},")
    known_answers(image, asm, hdr)
    asm.append('.section .note.GNU-stack,"",%progbits')
    hdr += ["static const struct site sites[] = {", *sites, "};"]
    (out / "sites.S").write_text("\n".join(asm) + "\n")
    (out / "sites.h").write_text("\n".join(hdr) + "\n")


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
