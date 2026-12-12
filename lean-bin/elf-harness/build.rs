//! Link musl 1.2.5's `memcpy`, `memset` and `memcmp`, unmodified, from the `libc.a` that
//! rustc 1.98.1 bundles for `aarch64-unknown-linux-musl`, and compile `rpq_compress_portable`
//! plus its out-of-line `schedule` from `../../rust/src/sha256.rs` into the same ELF.
//!
//! arm64-semantics' `VerifiedLibraries.Musl` proves the musl words directly. `rpq_compress_portable`
//! and `schedule` are compiled as a separate rlib + wrapper with `-C target-feature=-strict-align`
//! so LLVM keeps `schedule` out-of-line and emits AArch64 instructions covered by both
//! `arm64-semantics` and the independent `RpqBinary` / Sail cross-check; their `.rodata`
//! constants are placed in an executable read-only section (`.rxdata*`) so the ELF's existing
//! `.rodata`, `.text` and `.bss` layout stays at identical virtual addresses.
//! `build-harness.sh` pins the resulting ELF by SHA-256.
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

const SHF_ALLOC: u64 = 0x2;
const SHF_EXECINSTR: u64 = 0x4;
const SHF_MERGE: u64 = 0x10;
const SHF_STRINGS: u64 = 0x20;
const SHT_SYMTAB: u32 = 2;
const SHT_RELA: u32 = 4;
const R_AARCH64_ADR_PREL_PG_HI21: u32 = 275;

/// Rewrite `.rodata*` sections in an ELF64 little-endian relocatable object to `.rxdata*`
/// with `SHF_ALLOC | SHF_EXECINSTR` (clearing `SHF_MERGE | SHF_STRINGS`) so the linker places
/// them inside the `R E` load segment right after `.text` without shifting `LOAD 0` (`.rodata`).
/// Also returns the exact undefined symbol names for `panic_fmt` and `expect_failed` so the
/// linker can bind them to `rpq_panic_abort` (`exit(101)`).
fn rewrite_obj_and_find_panic_syms(obj_path: &Path) -> Vec<String> {
    let mut bytes = fs::read(obj_path).expect("read sha256_compress.o");
    assert!(bytes.len() >= 64 && &bytes[0..4] == b"\x7fELF" && bytes[4] == 2 && bytes[5] == 1);
    let e_shoff = u64::from_le_bytes(bytes[40..48].try_into().unwrap()) as usize;
    let e_shentsize = u16::from_le_bytes(bytes[58..60].try_into().unwrap()) as usize;
    let e_shnum = u16::from_le_bytes(bytes[60..62].try_into().unwrap()) as usize;
    let e_shstrndx = u16::from_le_bytes(bytes[62..64].try_into().unwrap()) as usize;
    assert!(e_shstrndx < e_shnum);

    let shstr_hdr = e_shoff + e_shstrndx * e_shentsize;
    let shstr_off =
        u64::from_le_bytes(bytes[shstr_hdr + 24..shstr_hdr + 32].try_into().unwrap()) as usize;

    let mut targets = Vec::new();
    let mut panic_syms = Vec::new();
    let mut k_page = 0;
    for i in 0..e_shnum {
        let hdr = e_shoff + i * e_shentsize;
        let sh_name = u32::from_le_bytes(bytes[hdr..hdr + 4].try_into().unwrap()) as usize;
        let sh_type = u32::from_le_bytes(bytes[hdr + 4..hdr + 8].try_into().unwrap());
        let name_start = shstr_off + sh_name;
        if bytes[name_start..].starts_with(b".rodata") {
            let next = bytes.get(name_start + 7).copied().unwrap_or(0);
            if next == 0 || next == b'.' {
                targets.push((hdr, name_start));
            }
        }
        if sh_type == SHT_RELA
            && bytes[name_start..].starts_with(b".rela.text.rpq_compress_portable\0")
        {
            let rela_off =
                u64::from_le_bytes(bytes[hdr + 24..hdr + 32].try_into().unwrap()) as usize;
            let rela_size =
                u64::from_le_bytes(bytes[hdr + 32..hdr + 40].try_into().unwrap()) as usize;
            let rela_entsize =
                u64::from_le_bytes(bytes[hdr + 56..hdr + 64].try_into().unwrap()) as usize;
            for off in (rela_off..rela_off + rela_size).step_by(rela_entsize) {
                let r_offset = u64::from_le_bytes(bytes[off..off + 8].try_into().unwrap());
                let r_info = u64::from_le_bytes(bytes[off + 8..off + 16].try_into().unwrap());
                // Prevent lld's adrp+add -> nop+adr relaxation for K table load while computing
                // the exact same 4 KiB page address (K is 256 bytes well inside one 4 KiB page).
                if r_offset == 0x54 && (r_info as u32) == R_AARCH64_ADR_PREL_PG_HI21 {
                    assert_eq!(&bytes[off + 16..off + 24], &0i64.to_le_bytes());
                    bytes[off + 16..off + 24].copy_from_slice(&4i64.to_le_bytes());
                    k_page += 1;
                }
            }
        }
        if sh_type == SHT_SYMTAB {
            let sym_off =
                u64::from_le_bytes(bytes[hdr + 24..hdr + 32].try_into().unwrap()) as usize;
            let sym_size =
                u64::from_le_bytes(bytes[hdr + 32..hdr + 40].try_into().unwrap()) as usize;
            let sym_link =
                u32::from_le_bytes(bytes[hdr + 40..hdr + 44].try_into().unwrap()) as usize;
            let sym_entsize =
                u64::from_le_bytes(bytes[hdr + 56..hdr + 64].try_into().unwrap()) as usize;
            let str_hdr = e_shoff + sym_link * e_shentsize;
            let str_off =
                u64::from_le_bytes(bytes[str_hdr + 24..str_hdr + 32].try_into().unwrap()) as usize;
            for off in (sym_off..sym_off + sym_size).step_by(sym_entsize) {
                let st_name = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap()) as usize;
                let st_shndx = u16::from_le_bytes(bytes[off + 6..off + 8].try_into().unwrap());
                if st_shndx == 0 && st_name != 0 {
                    let s = &bytes[str_off + st_name..];
                    let nul = s.iter().position(|&b| b == 0).unwrap_or(s.len());
                    if let Ok(sym) = std::str::from_utf8(&s[..nul]) {
                        if sym.ends_with("9panic_fmt") || sym.ends_with("13expect_failed") {
                            panic_syms.push(sym.to_string());
                        }
                    }
                }
            }
        }
    }
    assert_eq!(k_page, 1, "expected exactly one K page relocation");
    assert!(!targets.is_empty(), "missing constants");
    for (hdr, name_start) in targets {
        bytes[name_start..name_start + 7].copy_from_slice(b".rxdata");
        let flags = u64::from_le_bytes(bytes[hdr + 8..hdr + 16].try_into().unwrap());
        let new_flags = (flags | SHF_ALLOC | SHF_EXECINSTR) & !(SHF_MERGE | SHF_STRINGS);
        bytes[hdr + 8..hdr + 16].copy_from_slice(&new_flags.to_le_bytes());
    }
    fs::write(obj_path, bytes).expect("write rewritten sha256_compress.o");
    panic_syms.sort();
    panic_syms.dedup();
    panic_syms
}

fn main() {
    let rustc = env::var("RUSTC").unwrap();
    let sysroot = String::from_utf8(
        Command::new(&rustc)
            .args(["--print", "sysroot"])
            .output()
            .unwrap()
            .stdout,
    )
    .unwrap();
    let sysroot = PathBuf::from(sysroot.trim());
    let host = env::var("HOST").unwrap();
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let repo_root = manifest_dir
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap());

    let libc = sysroot.join("lib/rustlib/aarch64-unknown-linux-musl/lib/self-contained/libc.a");
    assert!(
        libc.exists(),
        "missing {} (rustup target add aarch64-unknown-linux-musl)",
        libc.display()
    );
    let lld = sysroot.join(format!("lib/rustlib/{host}/bin/gcc-ld/ld.lld"));
    let musl_out = out_dir.join("musl_mem.o");
    let status = Command::new(&lld)
        .args([
            "-r",
            "--undefined=memcpy",
            "--undefined=memset",
            "--undefined=memcmp",
        ])
        .arg(&libc)
        .arg("-o")
        .arg(&musl_out)
        .status()
        .unwrap();
    assert!(status.success(), "ld.lld -r musl_mem.o failed");
    println!("cargo:rustc-link-arg={}", musl_out.display());

    // Compile rpq_compress_portable + out-of-line schedule from ../../rust/src/sha256.rs.
    let home = env::var("HOME").unwrap_or_default();
    let mut common_flags: Vec<String> = vec![
        "--edition=2021".into(),
        "--target=aarch64-unknown-none".into(),
        "-C".into(),
        "opt-level=3".into(),
        "-C".into(),
        "relocation-model=static".into(),
        "-C".into(),
        "panic=abort".into(),
        "-C".into(),
        "force-unwind-tables=no".into(),
        "-C".into(),
        "target-feature=-strict-align".into(),
        "-C".into(),
        "codegen-units=1".into(),
        "-C".into(),
        "debuginfo=0".into(),
        "-C".into(),
        "overflow-checks=off".into(),
    ];
    if !home.is_empty() {
        common_flags.push(format!("--remap-path-prefix={home}=/home/build"));
    }
    common_flags.push(format!("--remap-path-prefix={}=/src", repo_root.display()));
    common_flags.push(format!("--remap-path-prefix={}=/out", out_dir.display()));

    let sha256_rlib = out_dir.join("libsha256_lib.rlib");
    let status = Command::new(&rustc)
        .args([
            "--crate-name=sha256_lib",
            "--crate-type=rlib",
            "-C",
            "metadata=sha256_lib",
        ])
        .args(&common_flags)
        .arg(manifest_dir.join("sha256_compress/lib.rs"))
        .arg("-o")
        .arg(&sha256_rlib)
        .status()
        .unwrap();
    assert!(status.success(), "rustc libsha256_lib.rlib failed");

    let wrap_obj = out_dir.join("sha256_wrap.o");
    let status = Command::new(&rustc)
        .args([
            "--crate-name=sha256_wrap",
            "--crate-type=lib",
            "--emit=obj",
            "-C",
            "metadata=sha256_wrap",
        ])
        .args(&common_flags)
        .arg(format!("--extern=sha256_lib={}", sha256_rlib.display()))
        .arg(manifest_dir.join("sha256_compress/wrap.rs"))
        .arg("-o")
        .arg(&wrap_obj)
        .status()
        .unwrap();
    assert!(status.success(), "rustc sha256_wrap.o failed");

    let sha256_obj = out_dir.join("sha256_compress.o");
    let status = Command::new(&lld)
        .args(["-r", "--undefined=rpq_compress_portable"])
        .arg(&wrap_obj)
        .arg(&sha256_rlib)
        .arg("-o")
        .arg(&sha256_obj)
        .status()
        .unwrap();
    assert!(status.success(), "ld.lld -r sha256_compress.o failed");
    let panic_syms = rewrite_obj_and_find_panic_syms(&sha256_obj);

    println!(
        "cargo:rustc-link-arg=-T{}",
        manifest_dir.join("harness.ld").display()
    );
    println!("cargo:rustc-link-arg=-z");
    println!("cargo:rustc-link-arg=max-page-size=0x1000");
    println!("cargo:rustc-link-arg={}", sha256_obj.display());
    println!("cargo:rustc-link-arg=-u");
    println!("cargo:rustc-link-arg=rpq_compress_portable");
    for sym in panic_syms {
        println!("cargo:rustc-link-arg=--defsym={sym}=rpq_panic_abort");
    }

    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=harness.ld");
    println!("cargo:rerun-if-changed=sha256_compress/lib.rs");
    println!("cargo:rerun-if-changed=sha256_compress/wrap.rs");
    println!("cargo:rerun-if-changed=../../rust/src/sha256.rs");
}
