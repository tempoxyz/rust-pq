//! The AlgorithmIdentifier of an SLH-DSA SubjectPublicKeyInfo or PKCS#8 PrivateKeyInfo
//! has no parameters (RFC 9909): keys whose identifier carries any are refused.
#![cfg(all(unix, feature = "alloc"))]

use pkcs8::der::asn1::{AnyRef, BitStringRef, OctetStringRef};
use pkcs8::der::Encode;
use pkcs8::spki::AlgorithmIdentifierRef;
use pkcs8::{DecodePrivateKey, DecodePublicKey, EncodePrivateKey, EncodePublicKey, PrivateKeyInfoRef, SubjectPublicKeyInfoRef};
use slh_dsa::{SigningKey, VerifyingKey};

macro_rules! set_tests {
    ($($name:ident: $p:ty;)*) => {$(
        mod $name {
            use super::*;
            type P = $p;

            fn key() -> SigningKey<P> {
                let name = <P as slh_dsa::ParameterSet>::NAME;
                let n = if name.contains("128") { 16 } else if name.contains("192") { 24 } else { 32 };
                let seed = |b: u8| -> Vec<u8> { (0..n as u8).map(|i| i.wrapping_mul(b).wrapping_add(3)).collect() };
                SigningKey::<P>::slh_keygen_internal(&seed(1), &seed(2), &seed(3))
            }

            #[test]
            fn algorithm_parameters_are_refused() {
                let sk = key();
                let vk: &VerifyingKey<P> = sk.as_ref();
                let spki_der = vk.to_public_key_der().unwrap();
                let pkcs8_der = sk.to_pkcs8_der().unwrap();
                let spki = SubjectPublicKeyInfoRef::try_from(spki_der.as_bytes()).unwrap();
                let info = PrivateKeyInfoRef::try_from(pkcs8_der.as_bytes()).unwrap();
                assert!(spki.algorithm.parameters.is_none() && info.algorithm.parameters.is_none());
                assert!(VerifyingKey::<P>::try_from(spki.clone()).is_ok());
                assert!(SigningKey::<P>::try_from(info.clone()).is_ok());
                let oid = spki.algorithm.oid;
                let octets = OctetStringRef::new(&[1, 2, 3]).unwrap();
                let vk_bytes = vk.to_bytes();
                let present = [("NULL", AnyRef::NULL), ("an OCTET STRING", AnyRef::from(octets))];
                for (what, params) in present {
                    let algorithm = AlgorithmIdentifierRef { oid, parameters: Some(params) };
                    let with = SubjectPublicKeyInfoRef { algorithm, subject_public_key: BitStringRef::from_bytes(&vk_bytes).unwrap() };
                    assert!(VerifyingKey::<P>::try_from(with.clone()).is_err(), "SPKI with {what} parameters accepted");
                    let der = with.to_der().unwrap();
                    assert!(VerifyingKey::<P>::from_public_key_der(&der).is_err(), "SPKI DER with {what} parameters accepted");

                    let raw = sk.to_vec();
                    let with = PrivateKeyInfoRef::new(algorithm, OctetStringRef::new(&raw).unwrap());
                    assert!(SigningKey::<P>::try_from(with.clone()).is_err(), "PKCS#8 with {what} parameters accepted");
                    let der = with.to_der().unwrap();
                    assert!(SigningKey::<P>::from_pkcs8_der(&der).is_err(), "PKCS#8 DER with {what} parameters accepted");
                }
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
