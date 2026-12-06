"""Extract the public SHAKE pure wrappers for kernel replay against the internal images."""

import argparse
import sys
from pathlib import Path

sys.dont_write_bytecode = True
from image import Image, require, sign_extend


def calls(image, pc, words):
    """Targets of the BL and B words of a function, with their indices."""
    return [
        (i, pc + 4 * i + 4 * sign_extend(w % 2**26, 26))
        for i, w in enumerate(words)
        if w >> 26 in (5, 37)
    ]


def certificate(image):
    free = image.function(b"___rust_dealloc", b"___rustc")[0]
    frame, frame_words = image.function(b"5shake3slh12with_context", b"6slhdsa")
    lines = [
        "import Spec.ArmPureWrapper",
        "import Spec.AppleVerifyBodyWitness",
        "import Spec.AppleInternalSignerWitness",
        "namespace LinkedApplePure",
        "open Spec.ArmPureWrapper",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 65536",
        f"def frameWords : Array Nat := {table(frame_words)}",
    ]
    first = {}
    for width in (128, 192, 256):
        n = width // 8
        mono = f"Kj{n:x}_EB6_".encode()
        roles = {
            "verify": (b"5shake3slh10slh_verify", b"5shake3slh19slh_verify_internal", b"5shake3slh16shake_verify_ctx"),
            "sign": (b"5shake3slh8slh_sign", b"5shake3slh17slh_sign_internal", b"5shake3slh14shake_sign_ctx"),
        }
        dispatchers = {}
        for role, (outer, core, fast) in roles.items():
            pc, words = image.function(outer + mono, b"6slhdsa")
            targets = {t for _, t in calls(image, pc, words)}
            fast_pc = image.function(fast + mono, b"6slhdsa")[0]
            core_pc = image.function(core + mono, b"6slhdsa")[0]
            require(
                {frame, fast_pc, core_pc, free} <= targets,
                f"unexpected SHAKE {role} dispatcher",
            )
            dispatchers[role] = (pc, words, fast_pc)
            if width == 128:
                first[role] = words
        for variant in "sf":
            profile = f"shake_{width}{variant}"
            for suffix, mode in [
                (b"6verify", "verify"),
                (b"10slh_verify", "verify"),
                (b"4sign", "sign"),
                (b"8slh_sign", "sign"),
                (b"18sign_deterministic", "deterministic"),
            ]:
                start, words = image.function(
                    suffix, b"6slhdsa4sets10" + profile.encode()
                )
                role = "verify" if mode == "verify" else "sign"
                dispatch, dispatch_words, fast = dispatchers[role]
                require(
                    [t for _, t in calls(image, start, words)] == [dispatch],
                    f"{profile} {mode} does not forward to its dispatcher",
                )
                name = profile + "_" + suffix.decode().lstrip("0123456789")
                internal = (
                    f"LinkedAppleVerifyBody.{profile}_image"
                    if mode == "verify"
                    else f"LinkedInternalSigner.{profile}"
                )
                par = internal + (".gate" if mode == "verify" else ".cfg")
                lines += [
                    f"def {name} : Image := ⟨.{mode},Spec.{profile}.n,{par}.param,{par}.params,"
                    f"Spec.{profile}.sigBytes,0x{start:x},{table(words)},0x{dispatch:x},{table(dispatch_words)},"
                    f"0x{frame:x},frameWords,{internal}.body,0x{fast:x},0x{free:x}⟩",
                    f"theorem {name}_paths : ∀ c s e, run {name} c s e = some (route {name}.mode c s e) := by decide +kernel",
                ]
                if mode == "verify":
                    lines += [
                        f"/-- The framed route replays the internal verifier. The context route is taken by",
                        f"the `shake_verify_ctx` contract `direct`. -/",
                        f"theorem {name}_eq {{msg ctx sig pk out r fast}} (f : Frame msg ctx)",
                        f"    (pub : execute {name} msg ctx sig = some r)",
                        f"    (core : Spec.ArmVerifyBody.run {internal} = some out)",
                        f"    (v : Spec.ArmVerifyBody.Callees Spec.{profile} f.payload sig pk)",
                        f"    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhVerifyInternal Spec.{profile} (Spec.withContext msg ctx) sig pk) :",
                        f"    verifyReturn r (Spec.ArmVerifyBody.returned v out) fast = Spec.slhVerify Spec.{profile} msg sig ctx pk :=",
                        f"  verify_eq {name}_paths rfl rfl pub (fun _ _ =>",
                        f"    (LinkedAppleVerifyBody.{profile}_eq core v).trans",
                        f"      (congrArg (fun m => Spec.slhVerifyInternal Spec.{profile} m sig pk) f.payload_eq)) direct",
                    ]
                else:
                    random = (
                        "(Spec.block Spec." + profile + " key 2)"
                        if mode == "deterministic"
                        else "rand"
                    )
                    args = (
                        "msg ctx key out r sig fast"
                        if mode == "deterministic"
                        else "msg ctx key rand out r sig fast"
                    )
                    lines += [
                        f"/-- The framed route replays the internal signer. The context route is taken by",
                        f"the `shake_sign_ctx` contract `direct`. -/",
                        f"theorem {name}_eq {{{args}}} (f : Frame msg ctx) (profile : Fin 4)",
                        f"    (pub : execute {name} msg ctx sig = some r)",
                        f"    (core : Spec.ArmInternalSigner.run {internal} profile = some out)",
                        f"    (v : Spec.ArmInternalSigner.Callees Spec.{profile} f.payload key {random})",
                        f"    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.{profile} (Spec.withContext msg ctx) key {random}) :",
                        f"    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.{profile} msg ctx key {random} :=",
                        f"  sign_eq {name}_paths (by decide) pub (fun _ _ =>",
                        f"    (LinkedInternalSigner.{profile}_eq profile core v).trans",
                        f"      (congrArg (fun m => Spec.slhSignInternal Spec.{profile} m key {random}) f.payload_eq)) direct",
                    ]
    controls = [
        ("wrongContext", "verify", True, 0xAA1503E5, 0xAA1403E5),
        ("wrongSignatureLength", "verify", True, 0xEB08009F, 0xEB08007F),
        ("wrongFastMessage", "verify", True, 0xAA0503E3, 0xAA0103E3),
        ("wrongForwardedKey", "sign", False, 0xAA0403E5, 0xAA0303E5),
        ("wrongSeed", "sign_deterministic", False, 0x3DC008A0, 0x3DC00CA0),
    ]
    for tag, op, dispatched, old, wrong in controls:
        a = "shake_128s_" + op
        if dispatched:
            field, words = "dispatchWords", first["verify" if op == "verify" else "sign"]
        else:
            field = "words"
            words = image.function(
                f"{len(op)}{op}".encode(), b"6slhdsa4sets10shake_128s"
            )[1]
        (i,) = [i for i, w in enumerate(words) if w == old]
        lines += [
            f"theorem {tag} : run {{{a} with {field} := {a}.{field}.set! {i} 0x{wrong:08x}}} true true false ≠",
            f"    some (route {a}.mode true true false) := by decide +kernel",
        ]
    return "\n".join(
        lines
        + [
            "#print axioms shake_128s_verify_eq",
            "#print axioms shake_256f_sign_deterministic_eq",
            "end LinkedApplePure",
            "",
        ]
    )


def table(words):
    return "#[" + ",\n ".join(
        ",".join(f"0x{w:08x}" for w in words[i : i + 8]) for i in range(0, len(words), 8)
    ) + "]"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    print(certificate(Image(parser.parse_args().binary.read_bytes())), end="")
