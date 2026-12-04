"""Regenerate the linked Apple SHA-2 internal verifier's Lean replay witnesses."""

import argparse
import hashlib
from pathlib import Path
import struct
import sys

sys.dont_write_bytecode = True
from image import Image, require, sign_extend
from verify_length_witness import literal


def gate(image):
    lines = [
        "import Spec.ArmVerifyLength",
        "namespace LinkedAppleSha2VerifyLength",
        "open Spec.ArmVerifyLength",
        "set_option maxRecDepth 65536",
        "set_option maxHeartbeats 0",
        "-- Mach-O SHA-256 " + hashlib.sha256(image.data).hexdigest(),
    ]
    for n in (16, 24, 32):
        suffix = f"Kj{n:x}_EB4_".encode()
        inner, words = image.function(
            b"6slhdsa3slh19slh_verify_internal" + suffix, b"6slhdsa"
        )
        hmsg, _ = image.function(b"6slhdsa4hash5h_msg" + suffix, b"6slhdsa")
        j = next(i for i, w in enumerate(words) if w & 0xFF00001F == 0x54000001)
        bl = next(i for i in range(j + 1, len(words)) if words[i] >> 26 == 37)
        common = [(inner + 4 * i, words[i]) for i in range(j - 1)]
        good = [(inner + 4 * i, words[i]) for i in range(j + 1, bl + 1)]
        i = j + sign_extend((words[j] >> 5) & 0x7FFFF, 19)
        reject = []
        for _ in range(30):
            require(0 <= i < len(words), "rejection word outside routine")
            w = words[i]
            reject.append((inner + 4 * i, w))
            if w == 0xD65F03C0:
                break
            i += sign_extend(w & 0x3FFFFFF, 26) if w >> 26 == 5 else 1
        else:
            raise ValueError("unterminated rejection")
        for v in "sf":
            label = f"sha2_{8 * n}{v}"
            entry, wrapper = image.function(
                f"{len(label)}{label}19slh_verify_internal".encode(), b"6slhdsa4sets"
            )
            (i,) = [t for t, w in enumerate(wrapper) if w & 0x9F00001F == 0x90000000]
            w = wrapper[i]
            page = ((entry + i * 4) & ~4095) + 4096 * sign_extend(
                ((w >> 5 & 0x7FFFF) << 2) | (w >> 29 & 3), 21
            )
            w = wrapper[i + 1]
            require(w & 0xFFC003FF == 0x91000000, "parameter load")
            param = page + (w >> 10 & 4095)
            name = label + "_path"
            pre = [(entry + 4 * i, w) for i, w in enumerate(wrapper)] + common
            lines += [
                f"def {name} : Path := ⟨{entry},{param},{list(image.read(b'__const', param, 36))},",
                f"  {literal(pre)},(0x{inner + 4 * (j - 1):x},0x{words[j - 1]:08x}),",
                f"  (0x{inner + 4 * j:x},0x{words[j]:08x}),{literal(reject)}⟩",
                f"def {label}_toHash := {literal(good)}".replace(
                    " :=", " : List (Nat × Nat) :=", 1
                ),
                f"theorem {label}_parameters : {name}.params = Spec.ArmKeygen.parameterBytes Spec.{label} := by decide",
                f"theorem {label}_guard : inspect {name} = some ⟨Spec.{label}.sigBytes,{good[0][0]},false⟩ := by decide",
                f"def {label}_malformed (msg sig pk : Spec.Bytes) (fits : sig.length < 2^64) (bad : sig.length ≠ Spec.{label}.sigBytes) :",
                f"    LinkedArm.Signer.VerifyTrace Spec.{label} msg sig pk false :=",
                f"  toVerifyTrace {label}_guard _ _ _ _ (rejects {label}_guard sig fits bad)",
                f"theorem {label}_hashCall : hashCall {name} {n} Spec.{label}.sigBytes 0x{hmsg:x} {label}_toHash = some (expectedCall {n}) := by decide",
            ]
    lines += [
        "theorem reversedLengthBranch : inspect {sha2_128s_path with branch := (sha2_128s_path.branch.1,sha2_128s_path.branch.2 ^^^ 1)} ≠",
        "    inspect sha2_128s_path := by decide",
        "theorem wrongRejection : inspect {sha2_128s_path with reject := sha2_128s_path.reject.map (fun (pc,w) => (pc,if w == 0x52800000 then 0x52800020 else w))} ≠",
        "    inspect sha2_128s_path := by decide",
    ]
    return "\n".join(lines + ["end LinkedAppleSha2VerifyLength", ""])


def body(image):
    lines = [
        "import Spec.ArmSha2Verify",
        "import Spec.AppleSha2VerifyLengthWitness",
        "namespace LinkedAppleSha2VerifyBody",
        "open Spec.ArmSha2Verify LinkedAppleSha2VerifyLength",
        "set_option maxRecDepth 65536",
        "set_option maxHeartbeats 0",
        "-- Mach-O SHA-256 " + hashlib.sha256(image.data).hexdigest(),
    ]

    def literals(address, count):
        for section, (va, sz, o) in image.sections.items():
            if va <= address <= va + sz - 4 * count:
                return list(
                    struct.unpack(
                        "<" + "I" * count, image.read(section, address, 4 * count)
                    )
                )
        raise ValueError("missing constants")

    def page(pc, w):
        require(w & 0x9F000000 == 0x90000000, "expected ADRP")
        imm = sign_extend(((w >> 5) & 0x7FFFF) << 2 | (w >> 29) & 3, 21)
        return (pc & ~0xFFF) + 4096 * imm

    def offset(w):
        if w & 0xFFC00000 == 0x3DC00000:
            return 16 * (w >> 10 & 0xFFF)
        require(w & 0xFFC00000 == 0x91000000, "expected page offset")
        return w >> 10 & 0xFFF

    def doubles(start, words):
        found = {}
        for j, w in enumerate(words):
            if w & 0xFFC00000 != 0xFD400000:
                continue
            base = w >> 5 & 31
            k = max(i for i in range(j) if words[i] & 0x9F00001F == 0x90000000 | base)
            address = page(start + 4 * k, words[k]) + 8 * (w >> 10 & 0xFFF)
            lo, hi = literals(address, 2)
            found[address] = lo | hi << 32
        return found

    def array(name, words):
        return (
            "def "
            + name
            + " : Array Nat := #["
            + ",\n".join(
                ",".join(hex(x) for x in words[j : j + 8])
                for j in range(0, len(words), 8)
            )
            + "]"
        )

    free = image.function(b"___rust_dealloc", b"___rustc")[0]
    bodies, hts, targets = {}, {}, {}
    for n in (16, 24, 32):

        def fn(stem):
            return image.function(
                b"6slhdsa" + stem + f"Kj{n:x}_EB4_".encode(), b"6slhdsa"
            )

        pc, ops = fn(b"3slh19slh_verify_internal")
        bodies[n] = (pc, ops)
        wordname = f"body{n}"
        lines.append(array(wordname, ops))
        calls = [
            fn(b"4hash5h_msg")[0],
            0,
            fn(b"4fors16fors_pk_from_sig")[0],
            fn(b"4xmss16xmss_pk_from_sig")[0],
            free,
        ]
        lits = doubles(pc, ops)
        targets[n] = calls
        if n == 16:
            j = next(i for i in range(len(ops)) if ops[i : i + 2] == [0x6E200800, 0x6F00E401])
            ht, htwords, seed = 0, "#[]", pc + 4 * j
            iv = page(seed + 16, ops[j + 4]) + offset(ops[j + 5])
            k = page(seed + 36, ops[j + 9]) + offset(ops[j + 10])
            tables = f"{literals(iv, 8)},{literals(k, 64)},(0x{iv:x},0x{k:x})"
            words = ops
        else:
            ht, hw = fn(b"2ht9ht_verify")
            htwords = f"ht{n}"
            lines.append(array(htwords, hw))
            hts[n] = hw
            lits.update(doubles(ht, hw))
            seed = fn(b"4hash8seed_ctx")[0]
            tables = "[],[],(0,0)"
        tables += ",[" + ",".join(f"(0x{a:x},0x{v:x})" for a, v in sorted(lits.items())) + "]"
        for v in "sf":
            label = f"sha2_{8 * n}{v}"
            lines += [
                f"def {label}_image : Image := ⟨⟨Spec.{label},{label}_path,{label}_toHash,0x{pc:x},{wordname},"
                + ",".join(hex(x) for x in calls)
                + f",0x{ht:x},{htwords}⟩,0x{seed:x},{tables}⟩",
                f"theorem {label}_checked : run {label}_image = some (expected Spec.{label}) := by decide +kernel",
                f"def {label}_trace {{msg sig pk events}} (actual : run {label}_image = some events)",
                f"    (v : Callees Spec.{label} msg sig pk) := trace actual {label}_checked (by decide) v",
                f"theorem {label}_eq {{msg sig pk events}} (actual : run {label}_image = some events)",
                f"    (v : Callees Spec.{label} msg sig pk) : returned v events = Spec.slhVerifyInternal Spec.{label} msg sig pk :=",
                f"  ({label}_trace actual v).eq_spec",
            ]
    def call(start, words, target):
        return next(
            j
            for j, w in enumerate(words)
            if w >> 26 == 0x25 and start + 4 * j + 4 * sign_extend(w & 0x3FFFFFF, 26) == target
        )

    def setter(words, j, rd, opcode):
        return max(i for i in range(j) if words[i] & 0xFF00001F == opcode | rd)

    def find(words, pattern):
        return next(j for j in range(len(words)) if words[j : j + len(pattern)] == pattern)

    pc16, words = bodies[16]
    _, _, forsAt, xmssAt, _ = targets[16]
    seedAt = find(words, [0x6E200800, 0x6F00E401])
    for name, j, mask in [
        ("wrongSeedRound", seedAt + words[seedAt:].index(0x5E034002), 0x1000),
        ("wrongForestInput", setter(words, call(pc16, words, forsAt), 1, 0x91000000), 0x400),
        ("wrongLayerSlice", setter(words, call(pc16, words, xmssAt), 2, 0x8B000000), 0x10000),
        ("wrongRoot", find(words, [0xA97623A9, 0xA9442BEB]) + 2, 0x10000),
    ]:
        lines += [
            f"theorem {name} : run {{sha2_128s_image with core := {{sha2_128s_image.core with words := body16.set! {j} 0x{words[j] ^ mask:08x}}}}} ≠",
            "    some (expected Spec.sha2_128s) := by decide +kernel",
        ]
    pc24, words24 = bodies[24]
    seed24 = image.function(b"6slhdsa4hash8seed_ctxKj18_EB4_", b"6slhdsa")[0]
    for name, label, field, arr, j, mask in [
        ("wrongWideSeed", "sha2_192s", "words", "body24", call(pc24, words24, seed24), 1),
        ("wrongWideKeyWord", "sha2_256s", "htWords", "ht32", find(hts[32], [0xFA4E0180, 0xFA4F01A0]) + 1, 32),
    ]:
        lines += [
            f"theorem {name} : run {{{label}_image with core := {{{label}_image.core with {field} := {arr}.set! {j} (({arr}[{j}]!) ^^^ {mask})}}}} ≠",
            f"    some (expected Spec.{label}) := by decide +kernel",
        ]
    lines += [
        "#print axioms sha2_128s_eq",
        "#print axioms sha2_192f_eq",
        "#print axioms sha2_256s_eq",
    ]
    return "\n".join(lines + ["end LinkedAppleSha2VerifyBody", ""])


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("executable", type=Path)
    p.add_argument("--body", action="store_true")
    a = p.parse_args()
    print((body if a.body else gate)(Image(a.executable.read_bytes())), end="")
