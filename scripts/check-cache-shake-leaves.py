#!/usr/bin/env python3
"""Differentially replay the five cache-private SHAKE leaves used by the assembly proof."""

import json
import os
import runpy
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "rust/src"
body = runpy.run_path(str(HERE / "check-cache-build.py"))["body"]


def module(name, file):
    return f"#[path = {json.dumps(str(file))}] mod {name};\n"


def main():
    os.environ["PATH"] = (
        str(Path.home() / ".cargo/bin") + os.pathsep + os.environ["PATH"]
    )
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        shake256_full = (SRC / "shake256.rs").read_text()
        shake256 = shake256_full[shake256_full.index("const RATE:"):]
        # Broadcast the portable FIPS permutation lane by lane. Production
        # packing, lane selection, sponge code, and signature assembly run as written.
        shim = """
pub mod parallel {
    pub const WIDTH: usize = REPLAY_WIDTH;
    pub type States = [[u64; WIDTH]; 25];
    pub static ENABLED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
    pub fn available() -> bool { ENABLED.load(std::sync::atomic::Ordering::Relaxed) }
    pub fn permute(words: &mut States) {
        for lane in 0..WIDTH {
            let mut state = core::array::from_fn(|i| words[i][lane]);
            super::permute(&mut state);
            for i in 0..25 { words[i][lane] = state[i]; }
        }
    }
}
"""
        root = "extern crate alloc;\nmod backend { use alloc::vec::Vec; use crate::{address::Adrs, params::Params}; pub fn shake_permute(_: &mut [u64; 25]) -> bool { false } pub fn shake_has_block_kernel() -> bool { false } pub fn shake_absorb_blocks(_: &mut [u64; 25], _: &[u8]) -> bool { false } pub fn shake_fors_node<const N: usize>(_: &[u8; N], _: u32, _: u32, _: &[u8; N], _: Adrs) -> Option<[u8; N]> { None } pub fn shake_fors_sign<const N: usize>(_: &Params, _: &[u32], _: &[u8; N], _: &[u8; N], _: Adrs) -> Option<Vec<u8>> { None } pub fn shake_fors_pk_from_sig<const N: usize>(_: &Params, _: &[u32], _: &[u8], _: &[u8; N], _: Adrs) -> Option<[u8; N]> { None } pub fn shake_wots_pk_gen<const N: usize>(_: &[u8; N], _: &[u8; N], _: Adrs) -> Option<[u8; N]> { None } pub fn shake_wots_sign<const N: usize>(_: &[u8; N], _: &[u8; N], _: Adrs, _: &[u32]) -> Option<Vec<u8>> { None } pub fn shake_wots_pk_from_sig<const N: usize>(_: &[u8], _: &[u8; N], _: Adrs, _: &[u32]) -> Option<[u8; N]> { None } }\nmod ctutils { pub trait CtEq { fn ct_eq(&self, other: &Self) -> Choice; } pub struct Choice(bool); impl Choice { pub fn to_bool(self) -> bool { self.0 } } impl CtEq for [u8] { fn ct_eq(&self, other: &Self) -> Choice { Choice(self == other) } } }\n"
        for name in ("address", "params"):
            root += module(name, SRC / (name + ".rs"))
        (folder / "util.rs").write_text((SRC / "util.rs").read_text().replace("ctutils::CtEq", "crate::ctutils::CtEq"))
        root += "mod util;\n"
        for name in ("hash", "fors"):
            root += module(name, SRC / "shake" / (name + ".rs"))
        xmss_src = (SRC / "xmss.rs").read_text()
        xmss_src = xmss_src.replace("use crate::family::{Family, Sha2, XmssNode};", "use crate::family::{Family, Shake as Sha2, XmssNode};")
        xmss_src = xmss_src[: xmss_src.index('#[cfg(all(feature = "simd", target_arch = "x86_64"')]
        (folder / "xmss.rs").write_text(xmss_src)
        family_shim = """
pub mod family {
    use alloc::vec::Vec;
    use crate::address::Adrs;
    pub struct Shake;
    pub trait Family<const N: usize> {
        type Seed;
        fn thash_pair(seed: &Self::Seed, adrs: &Adrs, left: &[u8; N], right: &[u8; N]) -> [u8; N];
        fn wots_pk_gen(sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> [u8; N];
        fn wots_sign(m: &[u8; N], sk_seed: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> Vec<u8>;
        fn wots_pk_from_sig(sig: &[u8], m: &[u8; N], seed: &Self::Seed, adrs: Adrs) -> [u8; N];
        fn xmss_node_simd(_sk_seed: &[u8; N], _i: u32, _z: u32, _seed: &Self::Seed, _adrs: Adrs) -> Option<[u8; N]> { None }
    }
    pub trait XmssNode<const N: usize>: Family<N> {
        fn xmss_node(sk_seed: &[u8; N], i: u32, z: u32, seed: &Self::Seed, adrs: Adrs) -> [u8; N];
    }
    impl<const N: usize> Family<N> for Shake {
        type Seed = [u8; N];
        fn thash_pair(seed: &[u8; N], adrs: &Adrs, left: &[u8; N], right: &[u8; N]) -> [u8; N] {
            crate::hash::thash_pair(seed, adrs, left, right)
        }
        fn wots_pk_gen(sk_seed: &[u8; N], seed: &[u8; N], adrs: Adrs) -> [u8; N] {
            crate::wots::wots_pk_gen(sk_seed, seed, adrs)
        }
        fn wots_sign(m: &[u8; N], sk_seed: &[u8; N], seed: &[u8; N], adrs: Adrs) -> Vec<u8> {
            crate::wots::wots_sign(m, sk_seed, seed, adrs)
        }
        fn wots_pk_from_sig(sig: &[u8], m: &[u8; N], seed: &[u8; N], adrs: Adrs) -> [u8; N] {
            crate::wots::wots_pk_from_sig(sig, m, seed, adrs)
        }
    }
    impl<const N: usize> XmssNode<N> for Shake {
        fn xmss_node(sk_seed: &[u8; N], i: u32, z: u32, seed: &Self::Seed, adrs: Adrs) -> [u8; N] {
            crate::xmss::xmss_node(sk_seed, i, z, seed, adrs)
        }
    }
}
"""
        root += family_shim + "mod xmss;\n"
        digits = body((SRC / "wots.rs").read_text(), "wots_digits")
        wots = (
            (SRC / "shake/wots.rs")
            .read_text()
            .replace(
                "use crate::wots::wots_digits;",
                "use crate::{util::base_2b, params::LG_W};",
            )
        )
        (folder / "wots.rs").write_text(wots + "\n" + digits)
        root += "mod wots; mod shake256;\n"
        cache = (SRC / "cache.rs").read_text().split("mod shake_ops {", 1)[1]
        private = cache[: cache.index("    fn fill_leaves_chunk")]
        root += "use address::{Adrs, FORS_TREE, TREE, WOTS_HASH}; use params::Params; use util::block;\n"
        root += (
            "mod cached {"
            + private
            + (HERE / "cache-proof/shake-leaves.rs").read_text()
            + "}\n"
        )
        root += 'fn main() { assert!(cfg!(any(all(target_arch="aarch64",target_endian="little"),all(target_arch="x86_64",target_feature="sse2"))));\n'
        for n in (16, 24, 32):
            for speed in ("S", "F"):
                root += f"cached::compare::<{n}>(&params::SHA2_{n * 8}{speed});\n"
        root += "}\n"
        (folder / "main.rs").write_text(root)
        for width in (3, 8):
            (folder / "shake256.rs").write_text(
                shake256 + shim.replace("REPLAY_WIDTH", str(width))
            )
            subprocess.run(
                [
                    "rustc",
                    "--edition=2021",
                    "--cfg",
                    'feature="simd"',
                    "-Awarnings",
                    "-O",
                    "-C",
                    "overflow-checks=yes",
                    "main.rs",
                ],
                cwd=folder,
                check=True,
            )
            subprocess.run([folder / "main"], check=True)
            print(
                f"Checked all six SHAKE sets with scalar and width-{width} cached primitives",
                flush=True,
            )


if __name__ == "__main__":
    main()
