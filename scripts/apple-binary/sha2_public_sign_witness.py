"""Extract the SHA-2 public signing entries and shared context/message dispatchers."""

import argparse
import sys
from pathlib import Path

sys.dont_write_bytecode = True
from image import Image, require, sign_extend


def array(words):
    return (
        "#["
        + ",\n".join(
            ",".join(hex(w) for w in words[i : i + 8]) for i in range(0, len(words), 8)
        )
        + "]"
    )


def certificate(image):
    free = image.function(b"___rust_dealloc", b"___rustc")[0]
    lines = [
        "import Spec.ArmSha2PublicSign",
        "import Spec.AppleSha2InternalSignerWitness",
        "import Spec.AppleSegmentedFrameWitness",
        "namespace LinkedAppleSha2PublicSign",
        "open Spec.ArmSha2PublicSign",
        "set_option maxRecDepth 65536",
        "set_option maxHeartbeats 0",
    ]
    frame, frame_words = image.function(b"3slh12with_context", b"6slhdsa3slh")
    lines.append("def frame : Array Nat := " + array(frame_words))
    for n in (16, 24, 32):
        dispatch, code = image.function(
            f"3slh8slh_signKj{n:x}_EB4_".encode(), b"6slhdsa"
        )
        lines.append(f"def dispatch{n} : Array Nat := " + array(code))
        for v in "sf":
            label = f"sha2_{8 * n}{v}"
            short = f"LinkedSha2InternalSigner.{label}"
            segmented = f"LinkedSegmentedFrame.{label}"
            for suffix, det in [
                (b"4sign", False),
                (b"8slh_sign", False),
                (b"18sign_deterministic", True),
            ]:
                addr, words = image.function(suffix, f"6slhdsa4sets9{label}".encode())
                name = label + "_" + suffix.decode().lstrip("0123456789")
                lines += [
                    f"def {name} : Image := ⟨Spec.{label}.n,{str(det).lower()},0x{addr:x},"
                    + array(words)
                    + f",0x{dispatch:x},dispatch{n},{short}.cfg.param,0x{frame:x},frame,{short}.body,{segmented}.entry,0x{free:x}⟩",
                    f"theorem {name}_checked (valid short : Bool) : run {name} valid short = some (expected valid short) := by",
                    "  cases valid <;> cases short <;> decide +kernel",
                ]
    dispatch, code = image.function(b"3slh8slh_signKj10_EB4_", b"6slhdsa")
    segmented = image.function(b"3slh7message4signKj10_EB6_", b"6slhdsa")[0]
    _, det = image.function(b"18sign_deterministic", b"6slhdsa4sets9sha2_128s")

    def find(words, test):
        (i,) = [i for i, w in enumerate(words) if test(i, w)]
        return i

    def cutoff(imm):
        return find(code, lambda _, w: w & 0xFFC0001F == 0xF100001F and w >> 10 & 0xFFF == imm)

    tail = find(
        code,
        lambda i, w: w >> 26 == 5 and dispatch + 4 * i + 4 * sign_extend(w % 2**26, 26) == segmented,
    )
    # The load of the descriptor's length word copied into the result.
    result = find(code, lambda i, w: w & 0xFFC003FF == 0xF94003E8 and code[i + 1] == 0xF9000B08)
    seed = find(det, lambda _, w: w & 0xFFC003FF == 0x3DC000A0)
    for tag, base, field, i, delta, valid, short in [
        ("wrongContextCutoff", "sign", "dispatchWords", cutoff(255), 1 << 10, False, True),
        ("wrongMessageCutoff", "sign", "dispatchWords", cutoff(1023), 1 << 10, True, False),
        ("wrongSegmentTarget", "sign", "dispatchWords", tail, 1, True, False),
        ("wrongResult", "sign", "dispatchWords", result, 1 << 10, True, True),
        ("wrongSeed", "sign_deterministic", "words", seed, 1 << 10, True, False),
    ]:
        name = "sha2_128s_" + base
        lines += [
            f"theorem {tag} : run {{{name} with {field} := {name}.{field}.modify {i} (· ^^^ {delta})}} {str(valid).lower()} {str(short).lower()} ≠",
            f"    some (expected {str(valid).lower()} {str(short).lower()}) := by decide +kernel",
        ]
    return "\n".join(lines + ["end LinkedAppleSha2PublicSign", ""])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary", type=Path)
    print(certificate(Image(p.parse_args().binary.read_bytes())), end="")
