use std::env;
use std::path::PathBuf;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=src/vg_helper.c");
    if env::var_os("CARGO_FEATURE_VALGRIND").is_none() {
        return;
    }

    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));
    let obj = out_dir.join("vg_helper.o");
    let lib = out_dir.join("libvg_helper.a");
    let cc = env::var("CC").unwrap_or_else(|_| "cc".to_string());

    let status = Command::new(&cc)
        .args(["-O2", "-c", "src/vg_helper.c", "-o"])
        .arg(&obj)
        .status()
        .unwrap_or_else(|e| panic!("failed to invoke C compiler '{cc}': {e}"));
    assert!(status.success(), "compiling src/vg_helper.c failed (is valgrind installed?)");

    let ar = env::var("AR").unwrap_or_else(|_| "ar".to_string());
    let status = Command::new(&ar)
        .args(["rcs"])
        .arg(&lib)
        .arg(&obj)
        .status()
        .unwrap_or_else(|e| panic!("failed to invoke archiver '{ar}': {e}"));
    assert!(status.success(), "archiving libvg_helper.a failed");

    println!("cargo:rustc-link-search=native={}", out_dir.display());
    println!("cargo:rustc-link-lib=static=vg_helper");
}
