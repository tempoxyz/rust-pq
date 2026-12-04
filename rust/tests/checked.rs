use std::cell::RefCell;

use slhdsa::params::SHA2_128F;
use slhdsa::{shake, slh, util};

fn key() -> Vec<u8> {
    let mut sk = vec![0u8; 64];
    let mut pk = vec![0u8; 32];
    slh::slh_keygen_internal::<16>(&SHA2_128F, &[1; 16], &[2; 16], &[3; 16], &mut sk, &mut pk);
    sk
}

#[test]
fn checked_signer_returns_the_signature() {
    let sk = key();
    let m = b"compute twice";
    let addrnd = [7u8; 16];
    let sig = slh::slh_sign_internal::<16>(&SHA2_128F, m, &sk, &addrnd);
    assert_eq!(slh::slh_sign_internal_checked::<16>(&SHA2_128F, m, &sk, &addrnd), Some(sig));
    let sig = shake::slh::slh_sign_internal::<16>(&SHA2_128F, m, &sk, &addrnd);
    assert_eq!(shake::slh::slh_sign_internal_checked::<16>(&SHA2_128F, m, &sk, &addrnd), Some(sig));
}

#[test]
fn compute_twice_calls_run_0_then_run_1() {
    let runs = RefCell::new(Vec::new());
    let out = util::compute_twice(&|run: u8| {
        runs.borrow_mut().push(run);
        vec![1, 2, 3]
    });
    assert_eq!(out, Some(vec![1, 2, 3]));
    assert_eq!(*runs.borrow(), [0, 1]);
}

#[test]
fn a_fault_in_either_run_releases_nothing() {
    let sk = key();
    let honest = slh::slh_sign_internal::<16>(&SHA2_128F, b"m", &sk, &[0; 16]);
    for faulted in [0u8, 1] {
        let out = util::compute_twice(&|run: u8| {
            let mut sig = honest.clone();
            if run == faulted {
                // a flipped bit in the layer-0 WOTS+ signature
                sig[16 + 33 * 7 * 16] ^= 1;
            }
            sig
        });
        assert_eq!(out, None);
    }
}
