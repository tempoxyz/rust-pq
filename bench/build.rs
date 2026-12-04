// Builds the two C implementations linked into the benchmark:
//  * c/ossl_harness.c against Homebrew OpenSSL (override with OPENSSL_DIR);
//  * vendor/slhdsa-c (portable C FIPS 205), with the flags of its own Makefile.
// An empty environment variable counts as unset, as with `${VAR:-default}` in run.sh, so the
// build and run.sh's log always name the same OpenSSL.

/// The value of an environment variable, or `default` when it is unset or empty.
fn env_or(name: &str, default: &str) -> String {
    println!("cargo:rerun-if-env-changed={name}");
    match std::env::var(name) {
        Ok(v) if !v.is_empty() => v,
        _ => default.to_string(),
    }
}

/// Rebuild when any C source or header under `dir` changes, subdirectories included: the cc
/// crate does not track the headers a translation unit includes (slh_dsa.c includes
/// test/my_dbg.h, for example).
fn rerun_if_c_changed(dir: &std::path::Path) {
    let mut entries: Vec<std::path::PathBuf> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|e| e.unwrap().path())
        .collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            rerun_if_c_changed(&p);
        } else if matches!(p.extension().and_then(|e| e.to_str()), Some("c" | "h")) {
            println!("cargo:rerun-if-changed={}", p.display());
        }
    }
}

fn main() {
    let ossl = env_or("OPENSSL_DIR", "/opt/homebrew/opt/openssl@4");
    rerun_if_c_changed("c".as_ref());
    cc::Build::new()
        .file("c/ossl_harness.c")
        .include(format!("{ossl}/include"))
        .compile("ossl_harness");
    println!("cargo:rustc-link-search=native={ossl}/lib");
    println!("cargo:rustc-link-lib=dylib=crypto");

    let d = "vendor/slhdsa-c";
    rerun_if_c_changed(d.as_ref());
    let mut b = cc::Build::new();
    for f in ["sha2_256.c", "sha2_512.c", "sha3_api.c", "sha3_f1600.c", "slh_dsa.c", "slh_prehash.c", "slh_sha2.c", "slh_shake.c"] {
        b.file(format!("{d}/{f}"));
    }
    b.include(d).flag("-O3").flag("-fomit-frame-pointer").flag("-std=c99").warnings(false).compile("slhdsac_ref");
}
