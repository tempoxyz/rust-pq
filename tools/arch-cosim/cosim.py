#!/usr/bin/env python3
"""Cross-ISA differential cosimulation driver for Aeneas.Std.CoreArch.

Validates all 54 AArch64 (46 NEON/SHA-2/SHA-3 register + 8 load/store) and
78 x86-64 (69 SSE2/SSSE3/SSE4.1/SHA-NI/AVX2/AVX-512 register + 9 load/store/gather)
intrinsics (132 total — 100% of rust-pq's SIMD footprint) against compiled Rust
binaries at both -O0 (debug) and -O3 (release).
"""

import argparse
import shlex
import subprocess
import sys
from pathlib import Path


class SplitMix64:
    def __init__(self, seed: int = 0x9E3779B97F4A7C15):
        self.state = seed & ((1 << 64) - 1)

    def next_u64(self) -> int:
        self.state = (self.state + 0x9E3779B97F4A7C15) & ((1 << 64) - 1)
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & ((1 << 64) - 1)
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & ((1 << 64) - 1)
        return (z ^ (z >> 31)) & ((1 << 64) - 1)

    def hex_bytes(self, n: int) -> str:
        out = bytearray()
        while len(out) < n:
            out.extend(self.next_u64().to_bytes(8, "little"))
        return out[:n].hex()


def corner_hex(n: int) -> list[str]:
    return [
        bytes([0x00] * n).hex(),
        bytes([0xFF] * n).hex(),
        bytes([0x80] * n).hex(),
        bytes([0x7F] * n).hex(),
        bytes([(i * 17 + 3) & 0xFF for i in range(n)]).hex(),
        bytes([0xAA if i % 2 == 0 else 0x55 for i in range(n)]).hex(),
    ]


def gen_arm_vectors(rng: SplitMix64, per_op: int) -> list[str]:
    vecs: list[str] = []

    def add_bin128(op: str):
        c = corner_hex(16)
        for a in c:
            for b in c[:3]:
                vecs.append(f"{op} {a} {b}")
        for _ in range(per_op):
            vecs.append(f"{op} {rng.hex_bytes(16)} {rng.hex_bytes(16)}")

    def add_tern128(op: str):
        c = corner_hex(16)
        for a in c[:3]:
            for b in c[:3]:
                vecs.append(f"{op} {a} {b} {c[4]}")
        for _ in range(per_op):
            vecs.append(f"{op} {rng.hex_bytes(16)} {rng.hex_bytes(16)} {rng.hex_bytes(16)}")

    def add_un128(op: str):
        for a in corner_hex(16):
            vecs.append(f"{op} {a}")
        for _ in range(per_op):
            vecs.append(f"{op} {rng.hex_bytes(16)}")

    for op in ["vaddq_u32", "vaddq_u64", "vandq_u32", "vorrq_u32", "veorq_u64", "vbicq_u64",
               "vsha256su0q_u32", "vsha512su0q_u64", "vrax1q_u64"]:
        add_bin128(op)

    for op in ["vsha256hq_u32", "vsha256h2q_u32", "vsha256su1q_u32",
               "vsha512hq_u64", "vsha512h2q_u64", "vsha512su1q_u64",
               "veor3q_u64", "vbcaxq_u64"]:
        add_tern128(op)

    for op in ["vget_low_u8", "vrev32q_u8", "vrev32q_u16", "vrev64q_u8",
               "vreinterpretq_u16_u32", "vreinterpretq_u16_u64", "vreinterpretq_u32_u16",
               "vreinterpretq_u32_u8", "vreinterpretq_u64_u8", "vreinterpretq_u8_u32",
               "vreinterpretq_u8_u64"]:
        add_un128(op)

    for op, sz in [("vcreate_u64", 8), ("vdup_n_u8", 1), ("vdup_n_u64", 8),
                   ("vdupq_n_u32", 4), ("vdupq_n_u64", 8)]:
        for a in corner_hex(sz):
            vecs.append(f"{op} {a}")
        for _ in range(per_op):
            vecs.append(f"{op} {rng.hex_bytes(sz)}")

    for op in ["vcombine_u8", "vcombine_u64"]:
        for a in corner_hex(8):
            vecs.append(f"{op} {a} {rng.hex_bytes(8)}")
        for _ in range(per_op):
            vecs.append(f"{op} {rng.hex_bytes(8)} {rng.hex_bytes(8)}")

    for imm in range(2):
        for _ in range(max(16, per_op // 2)):
            vecs.append(f"vgetq_lane_u64 {imm} {rng.hex_bytes(16)}")
            vecs.append(f"vextq_u64 {imm} {rng.hex_bytes(16)} {rng.hex_bytes(16)}")

    for imm in range(4):
        for _ in range(max(16, per_op // 4)):
            vecs.append(f"vsetq_lane_u32 {imm} {rng.hex_bytes(4)} {rng.hex_bytes(16)}")
            vecs.append(f"vextq_u32 {imm} {rng.hex_bytes(16)} {rng.hex_bytes(16)}")

    for imm in range(8):
        for _ in range(max(12, per_op // 8)):
            vecs.append(f"vsetq_lane_u16 {imm} {rng.hex_bytes(2)} {rng.hex_bytes(16)}")
            vecs.append(f"vextq_u16 {imm} {rng.hex_bytes(16)} {rng.hex_bytes(16)}")

    for n in range(32):
        for _ in range(8):
            vecs.append(f"vshlq_n_u32 {n} {rng.hex_bytes(16)}")
    for n in range(1, 33):
        for _ in range(8):
            vecs.append(f"vshrq_n_u32 {n} {rng.hex_bytes(16)}")
    for n in range(64):
        for _ in range(4):
            vecs.append(f"vshlq_n_u64 {n} {rng.hex_bytes(16)}")
            vecs.append(f"vxarq_u64 {n} {rng.hex_bytes(16)} {rng.hex_bytes(16)}")
    for n in range(1, 65):
        for _ in range(4):
            vecs.append(f"vsriq_n_u64 {n} {rng.hex_bytes(16)} {rng.hex_bytes(16)}")

    # AArch64 NEON Memory Loads & Stores (8)
    for _ in range(per_op):
        buf = rng.hex_bytes(64)
        off8 = rng.next_u64() % 57
        off16 = rng.next_u64() % 49
        off32 = (rng.next_u64() % 13) * 4
        off64 = (rng.next_u64() % 7) * 8
        vecs.append(f"vld1_u8 {buf} {off8}")
        vecs.append(f"vld1q_u8 {buf} {off16}")
        vecs.append(f"vld1q_u32 {buf} {off32}")
        vecs.append(f"vld1q_u64 {buf} {off64}")
        vecs.append(f"vst1_u8 {buf} {off8} {rng.hex_bytes(8)}")
        vecs.append(f"vst1q_u8 {buf} {off16} {rng.hex_bytes(16)}")
        vecs.append(f"vst1q_u32 {buf} {off32} {rng.hex_bytes(16)}")
        vecs.append(f"vst1q_u64 {buf} {off64} {rng.hex_bytes(16)}")

    return vecs


def gen_x86_vectors(rng: SplitMix64, per_op: int) -> list[str]:
    vecs: list[str] = []

    # SSE / SSSE3 / SSE4.1 (6)
    for _ in range(per_op):
        vecs.append("_mm_set_epi32 " + " ".join(rng.hex_bytes(4) for _ in range(4)))
        vecs.append(f"_mm_add_epi32 {rng.hex_bytes(16)} {rng.hex_bytes(16)}")
    for imm in list(range(33)) + [48, 255]:
        for _ in range(6):
            vecs.append(f"_mm_alignr_epi8 {imm} {rng.hex_bytes(16)} {rng.hex_bytes(16)}")
    for imm in range(256):
        vecs.append(f"_mm_blend_epi16 {imm} {rng.hex_bytes(16)} {rng.hex_bytes(16)}")
        vecs.append(f"_mm_shuffle_epi32 {imm} {rng.hex_bytes(16)}")
    for imm in range(4):
        for _ in range(max(16, per_op // 4)):
            vecs.append(f"_mm_extract_epi32 {imm} {rng.hex_bytes(16)}")
    vecs.append("_mm_setzero_si128")
    for _ in range(per_op):
        vecs.append(f"_mm_add_epi64 {rng.hex_bytes(16)} {rng.hex_bytes(16)}")
        vecs.append(f"_mm_xor_si128 {rng.hex_bytes(16)} {rng.hex_bytes(16)}")
    for imm in list(range(65)) + [128, 255]:
        for _ in range(3):
            vecs.append(f"_mm_slli_epi64 {imm} {rng.hex_bytes(16)}")
            vecs.append(f"_mm_srli_epi64 {imm} {rng.hex_bytes(16)}")

    # SHA-NI (3): exhaustive corner-pattern products (all-zero, all-one, sign-bit,
    # max-signed, ramp, alternating) to stress carries and rotate boundaries,
    # then random vectors.
    sha_corners = corner_hex(16)
    for a in sha_corners:
        for b in sha_corners:
            vecs.append(f"_mm_sha256msg1_epu32 {a} {b}")
            vecs.append(f"_mm_sha256msg2_epu32 {a} {b}")
            for k in sha_corners:
                vecs.append(f"_mm_sha256rnds2_epu32 {a} {b} {k}")
    for _ in range(per_op * 2):
        vecs.append(f"_mm_sha256rnds2_epu32 {rng.hex_bytes(16)} {rng.hex_bytes(16)} {rng.hex_bytes(16)}")
        vecs.append(f"_mm_sha256msg1_epu32 {rng.hex_bytes(16)} {rng.hex_bytes(16)}")
        vecs.append(f"_mm_sha256msg2_epu32 {rng.hex_bytes(16)} {rng.hex_bytes(16)}")

    # AVX2 + AVX-512VL 256-bit (15)
    vecs.append("_mm256_setzero_si256")
    for a in corner_hex(4):
        vecs.append(f"_mm256_set1_epi32 {a}")
    for _ in range(per_op):
        vecs.append(f"_mm256_set1_epi32 {rng.hex_bytes(4)}")
        vecs.append("_mm256_set_epi32 " + " ".join(rng.hex_bytes(4) for _ in range(8)))
        vecs.append(f"_mm256_broadcastsi128_si256 {rng.hex_bytes(16)}")
    for op in ["_mm256_add_epi32", "_mm256_mullo_epi32", "_mm256_and_si256",
               "_mm256_andnot_si256", "_mm256_or_si256", "_mm256_xor_si256",
               "_mm256_shuffle_epi8"]:
        for a in corner_hex(32)[:3]:
            vecs.append(f"{op} {a} {rng.hex_bytes(32)}")
        for _ in range(per_op):
            vecs.append(f"{op} {rng.hex_bytes(32)} {rng.hex_bytes(32)}")
    for imm in list(range(33)) + [64, 255]:
        for _ in range(4):
            vecs.append(f"_mm256_slli_epi32 {imm} {rng.hex_bytes(32)}")
            vecs.append(f"_mm256_srli_epi32 {imm} {rng.hex_bytes(32)}")
    for imm in range(34):
        for _ in range(4):
            vecs.append(f"_mm256_ror_epi32 {imm} {rng.hex_bytes(32)}")
    for imm in range(256):
        vecs.append(f"_mm256_ternarylogic_epi32 {imm} {rng.hex_bytes(32)} {rng.hex_bytes(32)} {rng.hex_bytes(32)}")
    for _ in range(per_op):
        vecs.append(f"_mm256_set_m128i {rng.hex_bytes(16)} {rng.hex_bytes(16)}")
        vecs.append(f"_mm256_add_epi64 {rng.hex_bytes(32)} {rng.hex_bytes(32)}")
    for imm in range(2):
        for _ in range(max(16, per_op // 2)):
            vecs.append(f"_mm256_extracti128_si256 {imm} {rng.hex_bytes(32)}")
    for imm in list(range(65)) + [128, 255]:
        for _ in range(3):
            vecs.append(f"_mm256_slli_epi64 {imm} {rng.hex_bytes(32)}")
            vecs.append(f"_mm256_srli_epi64 {imm} {rng.hex_bytes(32)}")
    for imm in list(range(33)) + [48, 255]:
        for _ in range(4):
            vecs.append(f"_mm256_alignr_epi8 {imm} {rng.hex_bytes(32)} {rng.hex_bytes(32)}")

    # AVX-512F + AVX-512BW 512-bit (35)
    vecs.append("_mm512_setzero_si512")
    for _ in range(per_op):
        vecs.append(f"_mm512_set1_epi32 {rng.hex_bytes(4)}")
        vecs.append(f"_mm512_set1_epi64 {rng.hex_bytes(8)}")
        vecs.append("_mm512_set_epi32 " + " ".join(rng.hex_bytes(4) for _ in range(16)))
        vecs.append(f"_mm512_broadcast_i32x4 {rng.hex_bytes(16)}")
    for op in ["_mm512_add_epi32", "_mm512_add_epi64", "_mm512_mullo_epi32",
               "_mm512_and_si512", "_mm512_or_si512", "_mm512_xor_si512",
               "_mm512_rolv_epi64", "_mm512_shuffle_epi8", "_mm512_permutexvar_epi64",
               "_mm512_unpacklo_epi32", "_mm512_unpackhi_epi32",
               "_mm512_unpacklo_epi64", "_mm512_unpackhi_epi64",
               "_mm512_cmpeq_epi32_mask", "_mm512_cmpge_epi32_mask", "_mm512_cmplt_epu32_mask"]:
        for a in corner_hex(64)[:3]:
            for b in corner_hex(64)[:2]:
                vecs.append(f"{op} {a} {b}")
        for _ in range(per_op):
            vecs.append(f"{op} {rng.hex_bytes(64)} {rng.hex_bytes(64)}")
    for a in corner_hex(64)[:2]:
        for b in corner_hex(64)[:2]:
            vecs.append(f"_mm512_permutex2var_epi32 {a} {rng.hex_bytes(64)} {b}")
    for _ in range(per_op):
        vecs.append(f"_mm512_permutex2var_epi32 {rng.hex_bytes(64)} {rng.hex_bytes(64)} {rng.hex_bytes(64)}")
    for imm in list(range(34)) + [65, 128, 255]:
        for _ in range(4):
            vecs.append(f"_mm512_slli_epi32 {imm} {rng.hex_bytes(64)}")
            vecs.append(f"_mm512_srli_epi32 {imm} {rng.hex_bytes(64)}")
            vecs.append(f"_mm512_ror_epi32 {imm} {rng.hex_bytes(64)}")
    for imm in list(range(65)) + [65, 128, 255]:
        for _ in range(3):
            vecs.append(f"_mm512_srli_epi64 {imm} {rng.hex_bytes(64)}")
            vecs.append(f"_mm512_ror_epi64 {imm} {rng.hex_bytes(64)}")
            vecs.append(f"_mm512_rol_epi64 {imm} {rng.hex_bytes(64)}")
    for imm in range(256):
        vecs.append(f"_mm512_ternarylogic_epi32 {imm} {rng.hex_bytes(64)} {rng.hex_bytes(64)} {rng.hex_bytes(64)}")
        vecs.append(f"_mm512_ternarylogic_epi64 {imm} {rng.hex_bytes(64)} {rng.hex_bytes(64)} {rng.hex_bytes(64)}")
    for k in ["0000", "ffff", "5555", "aaaa", "0001", "8000"] + [rng.hex_bytes(2) for _ in range(per_op)]:
        vecs.append(f"_mm512_mask_add_epi32 {rng.hex_bytes(64)} {k} {rng.hex_bytes(64)} {rng.hex_bytes(64)}")
        vecs.append(f"_mm512_mask_sub_epi32 {rng.hex_bytes(64)} {k} {rng.hex_bytes(64)} {rng.hex_bytes(64)}")
        vecs.append(f"_mm512_mask_mov_epi32 {rng.hex_bytes(64)} {k} {rng.hex_bytes(64)}")
    for k in ["00", "ff", "55", "aa", "01", "80"] + [rng.hex_bytes(1) for _ in range(per_op)]:
        vecs.append(f"_mm512_mask_xor_epi64 {rng.hex_bytes(64)} {k} {rng.hex_bytes(64)} {rng.hex_bytes(64)}")
        vecs.append(f"_mm512_mask_blend_epi64 {k} {rng.hex_bytes(64)} {rng.hex_bytes(64)}")

    # x86 AVX2 / AVX-512 Memory Loads, Stores & Gathers (9)
    def encode_i32_vec(vals: list[int]) -> str:
        return b"".join((v & 0xFFFFFFFF).to_bytes(4, "little") for v in vals).hex()

    for _ in range(per_op):
        buf = rng.hex_bytes(128)
        off64 = rng.next_u64() % 65
        vecs.append(f"_mm512_loadu_si512 {buf} {off64}")
        # Also test tight masked loads/stores where trailing disabled lanes exceed buf.len()
        k16_val = int.from_bytes(bytes.fromhex(rng.hex_bytes(2)), "little")
        max_l32 = max((j for j in range(16) if (k16_val >> j) & 1), default=-1)
        tight32 = max(1, (max_l32 + 1) * 4)
        off32 = rng.next_u64() % (129 - tight32)
        vecs.append(f"_mm512_maskz_loadu_epi32 {k16_val.to_bytes(2, 'little').hex()} {buf[: (off32 + tight32) * 2]} {off32}")
        k8_val = int.from_bytes(bytes.fromhex(rng.hex_bytes(1)), "little")
        max_l64 = max((j for j in range(8) if (k8_val >> j) & 1), default=-1)
        tight64 = max(1, (max_l64 + 1) * 8)
        off64m = rng.next_u64() % (129 - tight64)
        b_tight64 = buf[: (off64m + tight64) * 2]
        vecs.append(f"_mm512_maskz_loadu_epi64 {k8_val.to_bytes(1, 'little').hex()} {b_tight64} {off64m}")
        vecs.append(f"_mm512_mask_storeu_epi64 {k8_val.to_bytes(1, 'little').hex()} {b_tight64} {off64m} {rng.hex_bytes(64)}")

    for scale in (1, 2, 4, 8):
        for _ in range(max(32, per_op // 4)):
            buf = rng.hex_bytes(256)
            base = 128
            # Signed indices in [-128/scale .. (128-8)/scale] so positive & negative offsets stay in bounds
            lo_idx = -(base // scale)
            hi32 = (256 - base - 4) // scale
            hi64 = (256 - base - 8) // scale
            span32 = hi32 - lo_idx + 1
            span64 = hi64 - lo_idx + 1
            idx8_32 = [lo_idx + int(rng.next_u64() % span32) for _ in range(8)]
            idx16_32 = [lo_idx + int(rng.next_u64() % span32) for _ in range(16)]
            idx8_64 = [lo_idx + int(rng.next_u64() % span64) for _ in range(8)]
            vecs.append(f"_mm256_i32gather_epi32 {scale} {buf} {base} {encode_i32_vec(idx8_32)}")
            vecs.append(f"_mm512_i32gather_epi32 {scale} {encode_i32_vec(idx16_32)} {buf} {base}")
            vecs.append(f"_mm512_i32gather_epi64 {scale} {encode_i32_vec(idx8_64)} {buf} {base}")
            # Masked gathers: inject wild out-of-bounds indices on disabled lanes to prove no-fault masking!
            k16_v = int.from_bytes(bytes.fromhex(rng.hex_bytes(2)), "little")
            m_idx16 = [idx16_32[j] if ((k16_v >> j) & 1) else (0x7fff0000 if j % 2 == 0 else -0x7fff0000) for j in range(16)]
            vecs.append(f"_mm512_mask_i32gather_epi32 {scale} {rng.hex_bytes(64)} {k16_v.to_bytes(2, 'little').hex()} {encode_i32_vec(m_idx16)} {buf} {base}")
            k8_v = int.from_bytes(bytes.fromhex(rng.hex_bytes(1)), "little")
            m_idx8 = [idx8_64[j] if ((k8_v >> j) & 1) else (0x7fff0000 if j % 2 == 0 else -0x7fff0000) for j in range(8)]
            vecs.append(f"_mm512_mask_i32gather_epi64 {scale} {rng.hex_bytes(64)} {k8_v.to_bytes(1, 'little').hex()} {encode_i32_vec(m_idx8)} {buf} {base}")

    return vecs


def run_oracle(cmd: list[str], payload: str) -> list[str]:
    proc = subprocess.run(cmd, input=payload, text=True, capture_output=True)
    if proc.returncode != 0:
        raise RuntimeError(f"Oracle {cmd} failed (exit {proc.returncode}):\n{proc.stderr}")
    return [line.strip() for line in proc.stdout.splitlines() if line.strip()]


def compare(label: str, vectors: list[str], lean_out: list[str], hw_out: list[str]) -> None:
    if len(lean_out) != len(vectors) or len(hw_out) != len(vectors):
        raise RuntimeError(
            f"{label}: line count mismatch: vectors={len(vectors)} lean={len(lean_out)} hw={len(hw_out)}"
        )
    mismatches = 0
    for idx, (vec, l, h) in enumerate(zip(vectors, lean_out, hw_out)):
        if l != h:
            mismatches += 1
            if mismatches <= 10:
                print(f"MISMATCH [{label}] #{idx}: {vec}\n  Lean: {l}\n  HW:   {h}", file=sys.stderr)
    if mismatches:
        raise RuntimeError(f"{label}: {mismatches} mismatches out of {len(vectors)} vectors")
    ops = len({v.split()[0] for v in vectors})
    print(f"PASS [{label}]: {len(vectors)} vectors across {ops} intrinsics — 0 mismatches")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--arch", choices=["x86", "arm", "both"], default="both")
    ap.add_argument("--per-op", type=int, default=128)
    ap.add_argument("--seed", type=int, default=0x9E3779B97F4A7C15)
    ap.add_argument("--lean-bin", required=True)
    ap.add_argument("--x86-debug", default=None)
    ap.add_argument("--x86-release", default=None)
    ap.add_argument("--x86-runner", default="")
    ap.add_argument("--arm-debug", default=None)
    ap.add_argument("--arm-release", default=None)
    ap.add_argument("--arm-runner", default="")
    args = ap.parse_args()

    if args.arch in ("x86", "both") and not (args.x86_debug or args.x86_release):
        ap.error("--arch x86/both requires at least one of --x86-debug or --x86-release")
    if args.arch in ("arm", "both") and not (args.arm_debug or args.arm_release):
        ap.error("--arch arm/both requires at least one of --arm-debug or --arm-release")

    rng = SplitMix64(args.seed)
    comparisons = 0

    if args.arch in ("x86", "both"):
        vecs = gen_x86_vectors(rng, args.per_op)
        payload = "\n".join(vecs) + "\n"
        lean_out = run_oracle([args.lean_bin], payload)
        x86_runner = shlex.split(args.x86_runner)
        if args.x86_debug:
            hw_dbg = run_oracle(x86_runner + [args.x86_debug], payload)
            compare("x86-64 (-O0 debug)", vecs, lean_out, hw_dbg)
            comparisons += 1
        if args.x86_release:
            hw_rel = run_oracle(x86_runner + [args.x86_release], payload)
            compare("x86-64 (-O3 release)", vecs, lean_out, hw_rel)
            comparisons += 1

    if args.arch in ("arm", "both"):
        vecs = gen_arm_vectors(rng, args.per_op)
        payload = "\n".join(vecs) + "\n"
        lean_out = run_oracle([args.lean_bin], payload)
        arm_runner = shlex.split(args.arm_runner)
        if args.arm_debug:
            hw_dbg = run_oracle(arm_runner + [args.arm_debug], payload)
            compare("AArch64 (-O0 debug)", vecs, lean_out, hw_dbg)
            comparisons += 1
        if args.arm_release:
            hw_rel = run_oracle(arm_runner + [args.arm_release], payload)
            compare("AArch64 (-O3 release)", vecs, lean_out, hw_rel)
            comparisons += 1

    if comparisons == 0:
        raise RuntimeError("No differential comparisons were executed")


if __name__ == "__main__":
    main()
