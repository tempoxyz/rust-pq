//! `fors_node` must not wrap the tree index one past its last leaf.
//! With `i = u32::MAX` and `z = 0` the leaf's step range ended at `idx + 1`, which
//! wraps to 0 when overflow checks are off; such an index is now rejected.

use slhdsa::address::Adrs;
use slhdsa::fors::fors_node;
use slhdsa::hash::seed_ctx;

fn panic_message(e: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = e.downcast_ref::<&str>() {
        return s.to_string();
    }
    e.downcast_ref::<String>().cloned().unwrap_or_default()
}

#[test]
fn fors_node_rejects_wrapping_leaf_index() {
    let sk_seed = [0x5au8; 16];
    let seed = seed_ctx::<16>(&[0x11u8; 16]);
    let r = std::panic::catch_unwind(|| fors_node::<16>(&sk_seed, u32::MAX, 0, &seed, Adrs::new()));
    match r {
        Ok(_) => panic!("fors_node accepted i = u32::MAX, z = 0"),
        Err(e) => {
            let msg = panic_message(&*e);
            assert!(msg.starts_with("assertion failed"), "unexpected panic: {msg}");
        }
    }
}

#[test]
fn fors_node_accepts_last_valid_leaf() {
    let sk_seed = [0x5au8; 16];
    let seed = seed_ctx::<16>(&[0x11u8; 16]);
    let v = fors_node::<16>(&sk_seed, u32::MAX - 1, 0, &seed, Adrs::new());
    assert_ne!(v, sk_seed);
}
