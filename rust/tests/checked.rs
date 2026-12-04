use slhdsa::params::SHA2_128F;
use slhdsa::{sets, shake, slh};

fn key() -> Vec<u8> {
    let mut sk = vec![0u8; 64];
    let mut pk = vec![0u8; 32];
    slh::slh_keygen_internal::<16>(&SHA2_128F, &[1; 16], &[2; 16], &[3; 16], &mut sk, &mut pk);
    sk
}

#[test]
fn checked_internal_signer_returns_the_signature() {
    let sk = key();
    let m = b"compute twice";
    let addrnd = [7u8; 16];
    let sig = slh::slh_sign_internal::<16>(&SHA2_128F, m, &sk, &addrnd);
    assert_eq!(slh::slh_sign_internal_checked::<16>(&SHA2_128F, m, &sk, &addrnd), Some(sig));
    let sig = shake::slh::slh_sign_internal::<16>(&SHA2_128F, m, &sk, &addrnd);
    assert_eq!(shake::slh::slh_sign_internal_checked::<16>(&SHA2_128F, m, &sk, &addrnd), Some(sig));
}

#[test]
fn sign_checked_is_sign() {
    let (sk, _) = sets::sha2_128f::slh_keygen_internal(&[1; 16], &[2; 16], &[3; 16]);
    for m in [&b""[..], b"short", &[5u8; 2000]] {
        let sig = sets::sha2_128f::api::sign(m, b"ctx", &sk, &[9; 16]);
        assert!(sig.is_some());
        assert_eq!(sets::sha2_128f::api::sign_checked(m, b"ctx", &sk, &[9; 16]), sig);
        let sig = sets::shake_128f::api::sign(m, b"ctx", &sk, &[9; 16]);
        assert_eq!(sets::shake_128f::api::sign_checked(m, b"ctx", &sk, &[9; 16]), sig);
    }
    assert_eq!(sets::sha2_128f::api::sign_checked(b"m", &[0; 256], &sk, &[9; 16]), None);
}
