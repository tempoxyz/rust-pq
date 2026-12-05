#![allow(clippy::pedantic, clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing, reason = "test code")]
//! The `AlgorithmIdentifier` of an SLH-DSA `SubjectPublicKeyInfo` or PKCS#8
//! `PrivateKeyInfo` has no parameters (RFC 9909): keys whose identifier carries
//! any parameter value are rejected with the exact DER/PKCS#8 error variant.

use pkcs8::der::asn1::{AnyRef, BitStringRef, OctetStringRef};
use pkcs8::der::{Decode, Encode, ErrorKind, Tag};
use pkcs8::spki::{self, AlgorithmIdentifierRef};
use pkcs8::{DecodePrivateKey, DecodePublicKey, ObjectIdentifier, PrivateKeyInfoRef, SubjectPublicKeyInfoRef};
use slh_dsa::{ParameterSet, SigningKey, VerifyingKey};

fn assert_spki_params_rejected(err: spki::Error, context: &str) {
    match err {
        spki::Error::Asn1(der_err) => assert_eq!(
            der_err.kind(),
            ErrorKind::Value { tag: Tag::Sequence },
            "{context}: unexpected ASN.1 error kind: {der_err:?}"
        ),
        other => panic!("{context}: expected spki::Error::Asn1(Value {{ Sequence }}), got {other:?}"),
    }
}

fn assert_pkcs8_params_rejected(err: pkcs8::Error, context: &str) {
    assert!(
        matches!(err, pkcs8::Error::ParametersMalformed),
        "{context}: expected pkcs8::Error::ParametersMalformed, got {err:?}"
    );
}

fn assert_spki_oid_rejected(err: spki::Error, expected: ObjectIdentifier, context: &str) {
    assert!(
        matches!(err, spki::Error::OidUnknown { oid } if oid == expected),
        "{context}: expected spki::Error::OidUnknown({expected}), got {err:?}"
    );
}

fn assert_pkcs8_oid_rejected(err: pkcs8::Error, expected: ObjectIdentifier, context: &str) {
    assert!(
        matches!(err, pkcs8::Error::PublicKey(spki::Error::OidUnknown { oid }) if oid == expected),
        "{context}: expected pkcs8::Error::PublicKey(OidUnknown({expected})), got {err:?}"
    );
}

macro_rules! set_tests {
    ($($name:ident: $p:ty;)*) => {$(
        mod $name {
            use super::*;
            type P = $p;

            fn key() -> SigningKey<P> {
                let name = <P as ParameterSet>::NAME;
                let n = if name.contains("128") { 16 } else if name.contains("192") { 24 } else { 32 };
                let seed = |b: u8| -> Vec<u8> { (0..n as u8).map(|i| i.wrapping_mul(b).wrapping_add(3)).collect() };
                SigningKey::<P>::slh_keygen_internal(&seed(1), &seed(2), &seed(3))
            }

            #[test]
            fn algorithm_parameters_are_refused() {
                let sk = key();
                let vk: &VerifyingKey<P> = sk.as_ref();
                let oid = <P as ParameterSet>::ALGORITHM_OID;
                let vk_bytes = vk.to_bytes();
                let sk_bytes = sk.to_bytes();

                // Positive control: parameterless SPKI and PKCS#8 decode to the same key.
                let clean_alg = AlgorithmIdentifierRef { oid, parameters: None };
                let clean_spki = SubjectPublicKeyInfoRef {
                    algorithm: clean_alg,
                    subject_public_key: BitStringRef::from_bytes(vk_bytes.as_slice()).unwrap(),
                };
                let clean_pkcs8 = PrivateKeyInfoRef::new(
                    clean_alg,
                    OctetStringRef::new(sk_bytes.as_slice()).unwrap(),
                );
                assert!(clean_spki.algorithm.parameters.is_none());
                assert!(clean_pkcs8.algorithm.parameters.is_none());
                assert_eq!(
                    VerifyingKey::<P>::try_from(clean_spki.clone()).unwrap().to_bytes(),
                    vk_bytes
                );
                assert_eq!(
                    SigningKey::<P>::try_from(clean_pkcs8.clone()).unwrap().to_bytes(),
                    sk_bytes
                );
                assert_eq!(
                    VerifyingKey::<P>::from_public_key_der(&clean_spki.to_der().unwrap()).unwrap().to_bytes(),
                    vk_bytes
                );
                assert_eq!(
                    SigningKey::<P>::from_pkcs8_der(&clean_pkcs8.to_der().unwrap()).unwrap().to_bytes(),
                    sk_bytes
                );

                #[cfg(feature = "alloc")]
                {
                    use pkcs8::{EncodePrivateKey, EncodePublicKey};
                    let spki_doc = vk.to_public_key_der().unwrap();
                    let pkcs8_doc = sk.to_pkcs8_der().unwrap();
                    let spki_ref = SubjectPublicKeyInfoRef::try_from(spki_doc.as_bytes()).unwrap();
                    let pkcs8_ref = PrivateKeyInfoRef::try_from(pkcs8_doc.as_bytes()).unwrap();
                    assert!(spki_ref.algorithm.parameters.is_none());
                    assert!(pkcs8_ref.algorithm.parameters.is_none());
                }

                // Negative controls: any ASN.1 parameter type is rejected with the exact error variant.
                let empty_octets = OctetStringRef::new(&[]).unwrap();
                let octets = OctetStringRef::new(&[1, 2, 3]).unwrap();
                let integer = AnyRef::from_der(&[0x02, 0x01, 0x01]).unwrap();
                let bool_true = AnyRef::from_der(&[0x01, 0x01, 0xff]).unwrap();
                let empty_seq = AnyRef::from_der(&[0x30, 0x00]).unwrap();
                let oid_param = AnyRef::from(&oid);
                let present = [
                    ("NULL", AnyRef::NULL),
                    ("empty OCTET STRING", AnyRef::from(empty_octets)),
                    ("OCTET STRING", AnyRef::from(octets)),
                    ("INTEGER", integer),
                    ("BOOLEAN", bool_true),
                    ("empty SEQUENCE", empty_seq),
                    ("OID", oid_param),
                ];
                for (what, params) in present {
                    let algorithm = AlgorithmIdentifierRef { oid, parameters: Some(params) };
                    let with = SubjectPublicKeyInfoRef {
                        algorithm,
                        subject_public_key: BitStringRef::from_bytes(vk_bytes.as_slice()).unwrap(),
                    };
                    assert_spki_params_rejected(
                        VerifyingKey::<P>::try_from(with.clone()).unwrap_err(),
                        &format!("SPKI try_from with {what}"),
                    );
                    let der = with.to_der().unwrap();
                    assert_spki_params_rejected(
                        VerifyingKey::<P>::from_public_key_der(&der).unwrap_err(),
                        &format!("SPKI DER with {what}"),
                    );

                    let with = PrivateKeyInfoRef::new(
                        algorithm,
                        OctetStringRef::new(sk_bytes.as_slice()).unwrap(),
                    );
                    assert_pkcs8_params_rejected(
                        SigningKey::<P>::try_from(with.clone()).unwrap_err(),
                        &format!("PKCS#8 try_from with {what}"),
                    );
                    let der = with.to_der().unwrap();
                    assert_pkcs8_params_rejected(
                        SigningKey::<P>::from_pkcs8_der(&der).unwrap_err(),
                        &format!("PKCS#8 DER with {what}"),
                    );
                }

                // Wrong OID takes precedence and reports exact OidUnknown.
                let other_oid = if oid == <slh_dsa::Sha2_128s as ParameterSet>::ALGORITHM_OID {
                    <slh_dsa::Sha2_128f as ParameterSet>::ALGORITHM_OID
                } else {
                    <slh_dsa::Sha2_128s as ParameterSet>::ALGORITHM_OID
                };
                let wrong_alg = AlgorithmIdentifierRef { oid: other_oid, parameters: Some(AnyRef::NULL) };
                let wrong_spki = SubjectPublicKeyInfoRef {
                    algorithm: wrong_alg,
                    subject_public_key: BitStringRef::from_bytes(vk_bytes.as_slice()).unwrap(),
                };
                assert_spki_oid_rejected(
                    VerifyingKey::<P>::try_from(wrong_spki).unwrap_err(),
                    other_oid,
                    "SPKI wrong OID",
                );
                let wrong_pkcs8 = PrivateKeyInfoRef::new(
                    wrong_alg,
                    OctetStringRef::new(sk_bytes.as_slice()).unwrap(),
                );
                assert_pkcs8_oid_rejected(
                    SigningKey::<P>::try_from(wrong_pkcs8).unwrap_err(),
                    other_oid,
                    "PKCS#8 wrong OID",
                );
            }
        }
    )*};
}

set_tests! {
    sha2_128s: slh_dsa::Sha2_128s;
    sha2_128f: slh_dsa::Sha2_128f;
    sha2_192s: slh_dsa::Sha2_192s;
    sha2_192f: slh_dsa::Sha2_192f;
    sha2_256s: slh_dsa::Sha2_256s;
    sha2_256f: slh_dsa::Sha2_256f;
    shake_128s: slh_dsa::Shake128s;
    shake_128f: slh_dsa::Shake128f;
    shake_192s: slh_dsa::Shake192s;
    shake_192f: slh_dsa::Shake192f;
    shake_256s: slh_dsa::Shake256s;
    shake_256f: slh_dsa::Shake256f;
}
