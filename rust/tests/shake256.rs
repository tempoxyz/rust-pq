#![allow(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap,
    reason = "test and benchmark code: a panic is a failure report, and every input is fixed"
)]
use sha3::digest::{ExtendableOutput, Update};
use sha3::Shake256;

#[test]
fn shake256_matches_rustcrypto_across_rate_boundaries() {
    for length in [0, 1, 7, 8, 9, 128, 135, 136, 137, 271, 272, 273, 512] {
        let message: Vec<_> = (0..length).map(|i| (i * 37 + 13) as u8).collect();
        for output_length in [0, 7, 8, 9, 16, 24, 32, 49, 128, 135, 136, 137, 144, 273] {
            let mut expected = vec![0; output_length];
            Shake256::default()
                .chain(&message)
                .finalize_xof_into(&mut expected);
            let mut actual = vec![0; output_length];
            slhdsa::shake256::shake256(&message, &mut actual);
            assert_eq!(actual, expected, "input {length}, output {output_length}");
        }
    }
}
