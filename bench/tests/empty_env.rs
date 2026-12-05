//! An environment variable set to the empty string acts as unset, as with `${VAR:-default}` in
//! run.sh: `BENCH_ONLY=` keeps every implementation instead of only the verified ones.
//! (OPENSSL_DIR and BENCH_SETS are checked by scripts/check-build-inputs.sh.)

fn names() -> Vec<&'static str> {
    slhdsa_bench::all().iter().map(|i| i.name).collect()
}

// One test in this binary, so no other test reads the environment while it changes.
#[test]
fn empty_bench_only_selects_every_implementation() {
    std::env::remove_var("BENCH_REVERSE");
    std::env::remove_var("BENCH_ONLY");
    let unset = names();
    assert!(unset.len() > 3, "all() lists {unset:?}");
    std::env::set_var("BENCH_ONLY", "");
    let empty = names();
    std::env::remove_var("BENCH_ONLY");
    assert_eq!(empty, unset, "BENCH_ONLY= selects a different set than an unset BENCH_ONLY");
}
