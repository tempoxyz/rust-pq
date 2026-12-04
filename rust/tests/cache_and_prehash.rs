//! Top-tree caching (`cache`) and HashSLH-DSA (`prehash`) through the per-set
//! modules, for all twelve parameter sets: known answers from the ACVP vectors,
//! agreement with the uncached signer and with RustCrypto's `slh-dsa`, and
//! rejection of wrong lengths, long contexts, other keys and the other family.
#![cfg(feature = "platform-sha2")]

use sha2::Digest as _;
use sha3::digest::{ExtendableOutput as _, Update as _};
use slhdsa::cache::HashFamily;
use slhdsa::prehash::{self, PreHash};

const MODES: [PreHash; 4] = [PreHash::Sha256, PreHash::Sha512, PreHash::Shake128, PreHash::Shake256];

/// Deterministic SplitMix64 bytes, for reproducible inputs.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn bytes(&mut self, len: usize) -> Vec<u8> {
        (0..len).map(|_| self.next() as u8).collect()
    }
}

fn ref_prehash(ph: PreHash, msg: &[u8]) -> Vec<u8> {
    match ph {
        PreHash::Sha256 => sha2::Sha256::digest(msg).to_vec(),
        PreHash::Sha512 => sha2::Sha512::digest(msg).to_vec(),
        PreHash::Shake128 => {
            let mut out = vec![0u8; 32];
            sha3::Shake128::default().chain(msg).finalize_xof_into(&mut out);
            out
        }
        PreHash::Shake256 => {
            let mut out = vec![0u8; 64];
            sha3::Shake256::default().chain(msg).finalize_xof_into(&mut out);
            out
        }
    }
}

fn hex(v: &serde_json::Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap()).unwrap()
}

#[test]
fn shake128_matches_sha3_at_all_rate_boundaries() {
    let data = Rng(0x51a3_1280).bytes(10_000);
    // Every length 0..=350 crosses 0, 1 and 2 SHAKE128 rate blocks (168 bytes).
    for len in (0..=350).chain([512, 1024, 4096, 10_000]) {
        let mut want = [0u8; 32];
        sha3::Shake128::default().chain(&data[..len]).finalize_xof_into(&mut want);
        let mut got = [0u8; 32];
        prehash::shake128(&data[..len], &mut got);
        assert_eq!(got, want, "input length {len}");
    }
    for out_len in [0, 1, 16, 32, 64, 167, 168, 169, 336, 512] {
        let mut want = vec![0u8; out_len];
        sha3::Shake128::default().chain(&data[..400]).finalize_xof_into(&mut want);
        let mut got = vec![0u8; out_len];
        prehash::shake128(&data[..400], &mut got);
        assert_eq!(got, want, "output length {out_len}");
    }
}

#[test]
fn prehash_oids_and_digests_match_fips205() {
    let arc = |last: u8| [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, last];
    assert_eq!(PreHash::Sha256.oid_der(), &arc(0x01));
    assert_eq!(PreHash::Sha512.oid_der(), &arc(0x03));
    assert_eq!(PreHash::Shake128.oid_der(), &arc(0x0b));
    assert_eq!(PreHash::Shake256.oid_der(), &arc(0x0c));
    let mut rng = Rng(0x2050_cafe);
    for len in [0, 1, 55, 64, 128, 168, 1024, 4097] {
        let msg = rng.bytes(len);
        for ph in MODES {
            assert_eq!(ph.hash(&msg).len(), ph.digest_len());
            assert_eq!(ph.hash(&msg), ref_prehash(ph, &msg), "{ph:?}, length {len}");
        }
    }
}

/// One parameter set's per-set functions (`slhdsa::<set>`, `cache::<set>`,
/// `prehash::<set>`) and RustCrypto's, over slices so the tests can be generic.
trait Set {
    const NAME: &'static str;
    const VECTORS: &'static str;
    const FAMILY: HashFamily;
    const N: usize;
    const HP: u32;
    const SEED_BYTES: usize;
    const SIG_BYTES: usize;
    /// Whether precomputing all of layer d - 2 is affordable in a test.
    const PRECOMPUTE_D2: bool;
    type Cache: Clone + PartialEq + core::fmt::Debug + std::panic::RefUnwindSafe;
    type Other: Set;

    fn keygen(seeds: &[u8]) -> (Vec<u8>, Vec<u8>);
    fn sign(m: &[u8], ctx: &[u8], sk: &[u8], rand: &[u8]) -> Option<Vec<u8>>;
    fn sign_deterministic(m: &[u8], ctx: &[u8], sk: &[u8]) -> Option<Vec<u8>>;
    fn sign_internal(m: &[u8], sk: &[u8], rand: &[u8]) -> Vec<u8>;
    fn verify(m: &[u8], sig: &[u8], ctx: &[u8], pk: &[u8]) -> bool;

    fn keygen_with_cache(seeds: &[u8]) -> (Vec<u8>, Vec<u8>, Self::Cache);
    fn new_cache(sk: &[u8]) -> Self::Cache;
    fn precompute_layer_d2(cache: &mut Self::Cache, sk: &[u8]);
    fn with_layer_d2_capacity(cache: Self::Cache, capacity: usize) -> Self::Cache;
    fn cache_info(cache: &Self::Cache) -> (HashFamily, Vec<u8>, Vec<u8>, usize, usize, usize);
    fn matches_key(cache: &Self::Cache, sk: &[u8]) -> bool;
    fn sign_cached(m: &[u8], ctx: &[u8], sk: &[u8], rand: &[u8], cache: &Self::Cache) -> Option<Vec<u8>>;
    fn sign_deterministic_cached(m: &[u8], ctx: &[u8], sk: &[u8], cache: &Self::Cache) -> Option<Vec<u8>>;
    fn sign_internal_cached(m: &[u8], sk: &[u8], rand: &[u8], cache: &Self::Cache) -> Vec<u8>;
    fn sign_deterministic_cached_mut(m: &[u8], ctx: &[u8], sk: &[u8], cache: &mut Self::Cache) -> Option<Vec<u8>>;
    /// The other family's cache, for a set of the same sizes.
    fn sign_with_foreign_cache(m: &[u8], sk: &[u8], cache: &<Self::Other as Set>::Cache) -> Option<Vec<u8>>;
    fn hash_sign_with_foreign_cache(m: &[u8], sk: &[u8], cache: &<Self::Other as Set>::Cache) -> Option<Vec<u8>>;

    fn hash_slh_sign(m: &[u8], ctx: &[u8], ph: PreHash, sk: &[u8], rand: &[u8]) -> Option<Vec<u8>>;
    fn hash_slh_sign_deterministic(m: &[u8], ctx: &[u8], ph: PreHash, sk: &[u8]) -> Option<Vec<u8>>;
    fn hash_slh_sign_prehashed(d: &[u8], ctx: &[u8], ph: PreHash, sk: &[u8], rand: &[u8]) -> Option<Vec<u8>>;
    fn hash_slh_sign_prehashed_deterministic(d: &[u8], ctx: &[u8], ph: PreHash, sk: &[u8]) -> Option<Vec<u8>>;
    fn hash_slh_sign_cached(m: &[u8], ctx: &[u8], ph: PreHash, sk: &[u8], rand: &[u8], c: &Self::Cache) -> Option<Vec<u8>>;
    fn hash_slh_sign_deterministic_cached(m: &[u8], ctx: &[u8], ph: PreHash, sk: &[u8], c: &Self::Cache) -> Option<Vec<u8>>;
    fn hash_slh_sign_prehashed_cached(d: &[u8], ctx: &[u8], ph: PreHash, sk: &[u8], rand: &[u8], c: &Self::Cache) -> Option<Vec<u8>>;
    fn hash_slh_sign_prehashed_deterministic_cached(d: &[u8], ctx: &[u8], ph: PreHash, sk: &[u8], c: &Self::Cache) -> Option<Vec<u8>>;
    fn hash_slh_verify(m: &[u8], sig: &[u8], ctx: &[u8], ph: PreHash, pk: &[u8]) -> bool;
    fn hash_slh_verify_prehashed(d: &[u8], sig: &[u8], ctx: &[u8], ph: PreHash, pk: &[u8]) -> bool;

    /// RustCrypto: Algorithm 19 and 20 on the parts of a message.
    fn upstream_sign_internal(seeds: &[u8], parts: &[&[u8]], rand: Option<&[u8]>) -> Vec<u8>;
    fn upstream_verify_internal(seeds: &[u8], parts: &[&[u8]], sig: &[u8]) -> bool;
}

macro_rules! impl_set {
    ($ty:ident, $set:ident, $up:ident, $family:expr, $vectors:literal, $pre:expr, $other:ident) => {
        struct $ty;
        impl Set for $ty {
            const NAME: &'static str = stringify!($set);
            const VECTORS: &'static str = $vectors;
            const FAMILY: HashFamily = $family;
            const N: usize = slhdsa::$set::params::N;
            const HP: u32 = <slhdsa::$up as slhdsa::ParameterSet>::HP;
            const SEED_BYTES: usize = slhdsa::$set::params::SEED_BYTES;
            const SIG_BYTES: usize = slhdsa::$set::params::SIG_BYTES;
            const PRECOMPUTE_D2: bool = $pre;
            type Cache = slhdsa::cache::$set::Cache;
            type Other = $other;

            fn keygen(seeds: &[u8]) -> (Vec<u8>, Vec<u8>) {
                let mut sk = [0u8; slhdsa::$set::params::SK_BYTES];
                let mut pk = [0u8; slhdsa::$set::params::PK_BYTES];
                slhdsa::$set::api::keygen(seeds.try_into().unwrap(), &mut sk, &mut pk);
                (sk.to_vec(), pk.to_vec())
            }
            fn sign(m: &[u8], ctx: &[u8], sk: &[u8], rand: &[u8]) -> Option<Vec<u8>> {
                slhdsa::$set::api::sign(m, ctx, sk.try_into().unwrap(), rand.try_into().unwrap())
            }
            fn sign_deterministic(m: &[u8], ctx: &[u8], sk: &[u8]) -> Option<Vec<u8>> {
                slhdsa::$set::api::sign_deterministic(m, ctx, sk.try_into().unwrap())
            }
            fn sign_internal(m: &[u8], sk: &[u8], rand: &[u8]) -> Vec<u8> {
                slhdsa::$set::slh_sign_internal(m, sk.try_into().unwrap(), rand.try_into().unwrap())
            }
            fn verify(m: &[u8], sig: &[u8], ctx: &[u8], pk: &[u8]) -> bool {
                slhdsa::$set::api::verify(m, sig, ctx, pk.try_into().unwrap())
            }

            fn keygen_with_cache(seeds: &[u8]) -> (Vec<u8>, Vec<u8>, Self::Cache) {
                let mut sk = [0u8; slhdsa::$set::params::SK_BYTES];
                let mut pk = [0u8; slhdsa::$set::params::PK_BYTES];
                let c = slhdsa::cache::$set::keygen_with_cache(seeds.try_into().unwrap(), &mut sk, &mut pk);
                (sk.to_vec(), pk.to_vec(), c)
            }
            fn new_cache(sk: &[u8]) -> Self::Cache {
                slhdsa::cache::$set::new(sk.try_into().unwrap())
            }
            fn precompute_layer_d2(cache: &mut Self::Cache, sk: &[u8]) {
                slhdsa::cache::$set::precompute_layer_d2(cache, sk.try_into().unwrap())
            }
            fn with_layer_d2_capacity(cache: Self::Cache, capacity: usize) -> Self::Cache {
                cache.with_layer_d2_capacity(capacity)
            }
            fn cache_info(c: &Self::Cache) -> (HashFamily, Vec<u8>, Vec<u8>, usize, usize, usize) {
                (c.family(), c.pk_seed().to_vec(), c.pk_root().to_vec(), c.top_tree_nodes(), c.memory_bytes(), c.layer_d2_cached_trees())
            }
            fn matches_key(c: &Self::Cache, sk: &[u8]) -> bool {
                c.matches_key(sk)
            }
            fn sign_cached(m: &[u8], ctx: &[u8], sk: &[u8], rand: &[u8], c: &Self::Cache) -> Option<Vec<u8>> {
                slhdsa::cache::$set::sign_cached(m, ctx, sk.try_into().unwrap(), rand.try_into().unwrap(), c)
            }
            fn sign_deterministic_cached(m: &[u8], ctx: &[u8], sk: &[u8], c: &Self::Cache) -> Option<Vec<u8>> {
                slhdsa::cache::$set::sign_deterministic_cached(m, ctx, sk.try_into().unwrap(), c)
            }
            fn sign_internal_cached(m: &[u8], sk: &[u8], rand: &[u8], c: &Self::Cache) -> Vec<u8> {
                slhdsa::cache::$set::sign_internal_cached(m, sk.try_into().unwrap(), rand.try_into().unwrap(), c)
            }
            fn sign_deterministic_cached_mut(m: &[u8], ctx: &[u8], sk: &[u8], c: &mut Self::Cache) -> Option<Vec<u8>> {
                slhdsa::cache::$set::sign_deterministic_cached_mut(m, ctx, sk.try_into().unwrap(), c)
            }
            fn sign_with_foreign_cache(m: &[u8], sk: &[u8], c: &<Self::Other as Set>::Cache) -> Option<Vec<u8>> {
                slhdsa::cache::$set::sign_deterministic_cached(m, b"", sk.try_into().unwrap(), c)
            }
            fn hash_sign_with_foreign_cache(m: &[u8], sk: &[u8], c: &<Self::Other as Set>::Cache) -> Option<Vec<u8>> {
                prehash::$set::hash_slh_sign_deterministic_cached(m, b"", PreHash::Sha256, sk.try_into().unwrap(), c)
            }

            fn hash_slh_sign(m: &[u8], ctx: &[u8], ph: PreHash, sk: &[u8], rand: &[u8]) -> Option<Vec<u8>> {
                prehash::$set::hash_slh_sign(m, ctx, ph, sk.try_into().unwrap(), rand.try_into().unwrap())
            }
            fn hash_slh_sign_deterministic(m: &[u8], ctx: &[u8], ph: PreHash, sk: &[u8]) -> Option<Vec<u8>> {
                prehash::$set::hash_slh_sign_deterministic(m, ctx, ph, sk.try_into().unwrap())
            }
            fn hash_slh_sign_prehashed(d: &[u8], ctx: &[u8], ph: PreHash, sk: &[u8], rand: &[u8]) -> Option<Vec<u8>> {
                prehash::$set::hash_slh_sign_prehashed(d, ctx, ph, sk.try_into().unwrap(), rand.try_into().unwrap())
            }
            fn hash_slh_sign_prehashed_deterministic(d: &[u8], ctx: &[u8], ph: PreHash, sk: &[u8]) -> Option<Vec<u8>> {
                prehash::$set::hash_slh_sign_prehashed_deterministic(d, ctx, ph, sk.try_into().unwrap())
            }
            fn hash_slh_sign_cached(m: &[u8], ctx: &[u8], ph: PreHash, sk: &[u8], rand: &[u8], c: &Self::Cache) -> Option<Vec<u8>> {
                prehash::$set::hash_slh_sign_cached(m, ctx, ph, sk.try_into().unwrap(), rand.try_into().unwrap(), c)
            }
            fn hash_slh_sign_deterministic_cached(m: &[u8], ctx: &[u8], ph: PreHash, sk: &[u8], c: &Self::Cache) -> Option<Vec<u8>> {
                prehash::$set::hash_slh_sign_deterministic_cached(m, ctx, ph, sk.try_into().unwrap(), c)
            }
            fn hash_slh_sign_prehashed_cached(d: &[u8], ctx: &[u8], ph: PreHash, sk: &[u8], rand: &[u8], c: &Self::Cache) -> Option<Vec<u8>> {
                prehash::$set::hash_slh_sign_prehashed_cached(d, ctx, ph, sk.try_into().unwrap(), rand.try_into().unwrap(), c)
            }
            fn hash_slh_sign_prehashed_deterministic_cached(d: &[u8], ctx: &[u8], ph: PreHash, sk: &[u8], c: &Self::Cache) -> Option<Vec<u8>> {
                prehash::$set::hash_slh_sign_prehashed_deterministic_cached(d, ctx, ph, sk.try_into().unwrap(), c)
            }
            fn hash_slh_verify(m: &[u8], sig: &[u8], ctx: &[u8], ph: PreHash, pk: &[u8]) -> bool {
                prehash::$set::hash_slh_verify(m, sig, ctx, ph, pk.try_into().unwrap())
            }
            fn hash_slh_verify_prehashed(d: &[u8], sig: &[u8], ctx: &[u8], ph: PreHash, pk: &[u8]) -> bool {
                prehash::$set::hash_slh_verify_prehashed(d, sig, ctx, ph, pk.try_into().unwrap())
            }

            fn upstream_sign_internal(seeds: &[u8], parts: &[&[u8]], rand: Option<&[u8]>) -> Vec<u8> {
                let n = Self::N;
                let sk = upstream::SigningKey::<upstream::$up>::slh_keygen_internal(&seeds[..n], &seeds[n..2 * n], &seeds[2 * n..]);
                sk.slh_sign_internal(parts, rand).to_bytes().to_vec()
            }
            fn upstream_verify_internal(seeds: &[u8], parts: &[&[u8]], sig: &[u8]) -> bool {
                use upstream::signature::Keypair;
                let n = Self::N;
                let sk = upstream::SigningKey::<upstream::$up>::slh_keygen_internal(&seeds[..n], &seeds[n..2 * n], &seeds[2 * n..]);
                let sig = upstream::Signature::<upstream::$up>::try_from(sig).unwrap();
                sk.verifying_key().slh_verify_internal(parts, &sig).is_ok()
            }
        }
    };
}

impl_set!(Sha2_128s, sha2_128s, Sha2_128s, HashFamily::Sha2, "sha2-128s", false, Shake128s);
impl_set!(Sha2_128f, sha2_128f, Sha2_128f, HashFamily::Sha2, "sha2-128f", true, Shake128f);
impl_set!(Sha2_192s, sha2_192s, Sha2_192s, HashFamily::Sha2, "sha2-192s", false, Shake192s);
impl_set!(Sha2_192f, sha2_192f, Sha2_192f, HashFamily::Sha2, "sha2-192f", true, Shake192f);
impl_set!(Sha2_256s, sha2_256s, Sha2_256s, HashFamily::Sha2, "sha2-256s", false, Shake256s);
impl_set!(Sha2_256f, sha2_256f, Sha2_256f, HashFamily::Sha2, "sha2-256f", true, Shake256f);
impl_set!(Shake128s, shake_128s, Shake128s, HashFamily::Shake, "shake-128s", false, Sha2_128s);
impl_set!(Shake128f, shake_128f, Shake128f, HashFamily::Shake, "shake-128f", true, Sha2_128f);
impl_set!(Shake192s, shake_192s, Shake192s, HashFamily::Shake, "shake-192s", false, Sha2_192s);
impl_set!(Shake192f, shake_192f, Shake192f, HashFamily::Shake, "shake-192f", true, Sha2_192f);
impl_set!(Shake256s, shake_256s, Shake256s, HashFamily::Shake, "shake-256s", false, Sha2_256s);
impl_set!(Shake256f, shake_256f, Shake256f, HashFamily::Shake, "shake-256f", true, Sha2_256f);

fn seeds<S: Set>(tag: u64) -> Vec<u8> {
    Rng(tag).bytes(S::SEED_BYTES)
}

/// Known answers: the ACVP keyGen and sigGen vectors through the cached signers.
fn cache_matches_acvp<S: Set>() {
    let path = format!("{}/../vectors/slh-dsa-{}.json", env!("CARGO_MANIFEST_DIR"), S::VECTORS);
    let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    let mut keys = 0;
    for g in v["keyGen"].as_array().unwrap() {
        for t in g["tests"].as_array().unwrap().iter().take(2) {
            let seeds = [hex(&t["skSeed"]), hex(&t["skPrf"]), hex(&t["pkSeed"])].concat();
            let (sk, pk, c) = S::keygen_with_cache(&seeds);
            assert_eq!(sk, hex(&t["sk"]), "{} tcId {}", S::NAME, t["tcId"]);
            assert_eq!(pk, hex(&t["pk"]), "{} tcId {}", S::NAME, t["tcId"]);
            assert!(S::matches_key(&c, &sk));
            keys += 1;
        }
    }
    assert!(keys >= 2);
    let mut sigs = 0;
    for g in v["sigGen"].as_array().unwrap() {
        let det = g["deterministic"].as_bool().unwrap();
        let internal = g["signatureInterface"] == "internal";
        for t in g["tests"].as_array().unwrap().iter().take(1) {
            let sk = hex(&t["sk"]);
            let c = S::new_cache(&sk);
            let rand = if det { sk[2 * S::N..3 * S::N].to_vec() } else { hex(&t["additionalRandomness"]) };
            let msg = hex(&t["message"]);
            let got = if internal {
                S::sign_internal_cached(&msg, &sk, &rand, &c)
            } else if det {
                S::sign_deterministic_cached(&msg, &hex(&t["context"]), &sk, &c).unwrap()
            } else {
                S::sign_cached(&msg, &hex(&t["context"]), &sk, &rand, &c).unwrap()
            };
            assert!(got == hex(&t["signature"]), "{} tcId {}", S::NAME, t["tcId"]);
            sigs += 1;
        }
    }
    assert!(sigs >= 2);
}

fn cache_matches_uncached<S: Set>() {
    let seeds = seeds::<S>(0x100);
    let (sk_ref, pk_ref) = S::keygen(&seeds);
    let (sk, pk, cache) = S::keygen_with_cache(&seeds);
    assert_eq!((&sk, &pk), (&sk_ref, &pk_ref));
    let nodes = (1usize << (S::HP + 1)) - 1;
    assert_eq!(S::cache_info(&cache), (S::FAMILY, pk[..S::N].to_vec(), pk[S::N..].to_vec(), nodes, nodes * S::N, 0));
    assert!(S::matches_key(&cache, &sk));
    assert_eq!(S::new_cache(&sk), cache);

    let mut rng = Rng(0x200);
    // Short messages, the segmented path (>= 1024 bytes), and the longest context.
    for (msg_len, ctx_len) in [(0usize, 0usize), (37, 11), (1023, 255), (1024, 255), (1025, 255)] {
        let (msg, ctx, rand) = (rng.bytes(msg_len), rng.bytes(ctx_len), rng.bytes(S::N));
        let hedged = S::sign_cached(&msg, &ctx, &sk, &rand, &cache).unwrap();
        assert_eq!(hedged.len(), S::SIG_BYTES);
        assert!(hedged == S::sign(&msg, &ctx, &sk, &rand).unwrap());
        assert!(S::verify(&msg, &hedged, &ctx, &pk));
        let det = S::sign_deterministic_cached(&msg, &ctx, &sk, &cache).unwrap();
        assert!(det == S::sign_deterministic(&msg, &ctx, &sk).unwrap());
        assert!(S::sign_internal_cached(&msg, &sk, &rand, &cache) == S::sign_internal(&msg, &sk, &rand));
    }
}

fn layer_d2_caches_match_uncached<S: Set>() {
    let (sk, _, cache) = S::keygen_with_cache(&seeds::<S>(0x300));
    if S::PRECOMPUTE_D2 {
        let mut full = cache.clone();
        S::precompute_layer_d2(&mut full, &sk);
        assert_eq!(S::cache_info(&full).5, 1usize << S::HP);
        for i in 0..3u8 {
            let m = [i; 48];
            assert!(S::sign_deterministic_cached(&m, b"d2", &sk, &full) == S::sign_deterministic(&m, b"d2", &sk));
        }
    }
    // Most recently used layer d - 2 trees: miss, fill, hit, evict.
    let mut mru = S::with_layer_d2_capacity(cache, 2);
    for m in [b"alpha".as_slice(), b"beta", b"alpha", b"gamma", b"delta"] {
        assert!(S::sign_deterministic_cached_mut(m, b"mru", &sk, &mut mru) == S::sign_deterministic(m, b"mru", &sk));
        assert!(S::cache_info(&mru).5 <= 2);
    }
    assert!(S::cache_info(&mru).5 >= 1);
}

fn hash_slh_dsa_matches_upstream<S: Set>() {
    let seeds = seeds::<S>(0x400);
    let (sk, pk, cache) = S::keygen_with_cache(&seeds);
    let mut rng = Rng(0x500);
    let (msg, ctx, rand) = (rng.bytes(2049), rng.bytes(19), rng.bytes(S::N));
    for ph in MODES {
        let digest = ref_prehash(ph, &msg);
        let parts: [&[u8]; 4] = [&[1u8, ctx.len() as u8], &ctx, ph.oid_der(), &digest];
        let hedged = S::hash_slh_sign(&msg, &ctx, ph, &sk, &rand).unwrap();
        let det = S::hash_slh_sign_deterministic(&msg, &ctx, ph, &sk).unwrap();
        // RustCrypto's Algorithm 19 on FIPS 205's HashSLH-DSA framing.
        assert!(hedged == S::upstream_sign_internal(&seeds, &parts, Some(&rand)), "{ph:?}");
        assert!(det == S::upstream_sign_internal(&seeds, &parts, None), "{ph:?}");
        assert!(S::upstream_verify_internal(&seeds, &parts, &hedged));
        // Every other signer gives the same bytes.
        assert!(S::hash_slh_sign_prehashed(&digest, &ctx, ph, &sk, &rand).unwrap() == hedged);
        assert!(S::hash_slh_sign_prehashed_deterministic(&digest, &ctx, ph, &sk).unwrap() == det);
        assert!(S::hash_slh_sign_cached(&msg, &ctx, ph, &sk, &rand, &cache).unwrap() == hedged);
        assert!(S::hash_slh_sign_deterministic_cached(&msg, &ctx, ph, &sk, &cache).unwrap() == det);
        assert!(S::hash_slh_sign_prehashed_cached(&digest, &ctx, ph, &sk, &rand, &cache).unwrap() == hedged);
        assert!(S::hash_slh_sign_prehashed_deterministic_cached(&digest, &ctx, ph, &sk, &cache).unwrap() == det);
        assert!(S::hash_slh_verify(&msg, &hedged, &ctx, ph, &pk));
        assert!(S::hash_slh_verify(&msg, &det, &ctx, ph, &pk));
        assert!(S::hash_slh_verify_prehashed(&digest, &hedged, &ctx, ph, &pk));
    }
}

fn hash_slh_dsa_rejects<S: Set>() {
    let (sk, pk) = S::keygen(&seeds::<S>(0x600));
    let mut rng = Rng(0x700);
    let (msg, ctx, rand) = (rng.bytes(2049), rng.bytes(19), rng.bytes(S::N));
    let sig = S::hash_slh_sign(&msg, &ctx, PreHash::Sha256, &sk, &rand).unwrap();
    let pure = S::sign_deterministic(&msg, &ctx, &sk).unwrap();
    // Domain separation from pure SLH-DSA, and between pre-hash functions.
    assert!(!S::verify(&msg, &sig, &ctx, &pk));
    assert!(!S::hash_slh_verify(&msg, &pure, &ctx, PreHash::Sha256, &pk));
    assert!(!S::hash_slh_verify(&msg, &sig, &ctx, PreHash::Shake128, &pk));
    // Tampering.
    let mut bad = msg.clone();
    bad[0] ^= 1;
    assert!(!S::hash_slh_verify(&bad, &sig, &ctx, PreHash::Sha256, &pk));
    assert!(!S::hash_slh_verify(&msg, &sig, b"other", PreHash::Sha256, &pk));
    let mut bad = sig.clone();
    bad[S::SIG_BYTES / 2] ^= 0x80;
    assert!(!S::hash_slh_verify(&msg, &bad, &ctx, PreHash::Sha256, &pk));
}

/// The byte entry points refuse wrong lengths and long contexts.
fn byte_entry_points_reject_bad_input<S: Set>() {
    let (sk, pk, cache) = S::keygen_with_cache(&seeds::<S>(0x800));
    let rand = vec![7u8; S::N];
    let long_ctx = [0x42u8; 256];
    let sig = S::hash_slh_sign(b"m", b"", PreHash::Sha256, &sk, &rand).unwrap();
    let digest = ref_prehash(PreHash::Sha256, b"m");
    assert!(S::sign_cached(b"m", &long_ctx, &sk, &rand, &cache).is_none());
    assert!(S::sign_deterministic_cached(b"m", &long_ctx, &sk, &cache).is_none());
    assert!(S::sign_deterministic_cached_mut(b"m", &long_ctx, &sk, &mut cache.clone()).is_none());
    assert!(S::hash_slh_sign(b"m", &long_ctx, PreHash::Sha256, &sk, &rand).is_none());
    assert!(S::hash_slh_sign_deterministic(b"m", &long_ctx, PreHash::Sha256, &sk).is_none());
    assert!(S::hash_slh_sign_cached(b"m", &long_ctx, PreHash::Sha256, &sk, &rand, &cache).is_none());
    assert!(S::hash_slh_sign_prehashed(&digest, &long_ctx, PreHash::Sha256, &sk, &rand).is_none());
    assert!(!S::hash_slh_verify(b"m", &sig, &long_ctx, PreHash::Sha256, &pk));
    assert!(!S::hash_slh_verify_prehashed(&digest, &sig, &long_ctx, PreHash::Sha256, &pk));
    for ph in MODES {
        for len in [0, ph.digest_len() - 1, ph.digest_len() + 1] {
            let d = vec![0u8; len];
            assert!(S::hash_slh_sign_prehashed(&d, b"", ph, &sk, &rand).is_none(), "{ph:?} digest {len}");
            assert!(S::hash_slh_sign_prehashed_deterministic(&d, b"", ph, &sk).is_none());
            assert!(S::hash_slh_sign_prehashed_cached(&d, b"", ph, &sk, &rand, &cache).is_none());
            assert!(S::hash_slh_sign_prehashed_deterministic_cached(&d, b"", ph, &sk, &cache).is_none());
            assert!(!S::hash_slh_verify_prehashed(&d, &sig, b"", ph, &pk));
        }
    }
    let mut long = sig.clone();
    long.push(0);
    for bad in [&sig[..0], &sig[..1], &sig[..S::SIG_BYTES - 1], &long[..]] {
        assert!(!S::hash_slh_verify(b"m", bad, b"", PreHash::Sha256, &pk));
        assert!(!S::hash_slh_verify_prehashed(&digest, bad, b"", PreHash::Sha256, &pk));
        assert!(!S::verify(b"m", bad, b"", &pk));
    }
}

/// A cache built for another key, or for the other hash family, is refused.
fn cache_rejects_other_keys_and_families<S: Set>() {
    let (_, _, cache) = S::keygen_with_cache(&seeds::<S>(0x900));
    let (other_sk, _) = S::keygen(&seeds::<S>(0xa00));
    assert!(!S::matches_key(&cache, &other_sk));
    assert!(std::panic::catch_unwind(|| S::sign_deterministic_cached(b"m", b"", &other_sk, &cache)).is_err());
    let (sk, _, foreign) = <S::Other as Set>::keygen_with_cache(&seeds::<S>(0xb00));
    assert!(std::panic::catch_unwind(|| S::sign_with_foreign_cache(b"m", &sk, &foreign)).is_err());
    assert!(std::panic::catch_unwind(|| S::hash_sign_with_foreign_cache(b"m", &sk, &foreign)).is_err());
}

/// The cache keys on the public half of the private key: a changed SK.seed is
/// not detected, and the signature differs from a fresh one only in the
/// top tree's authentication path.
fn cache_keys_on_the_public_half<S: Set>() {
    let (mut sk, _, cache) = S::keygen_with_cache(&seeds::<S>(0xc00));
    sk[0] ^= 1;
    assert!(S::matches_key(&cache, &sk));
    let cached = S::sign_deterministic_cached(b"m", b"", &sk, &cache).unwrap();
    let fresh = S::sign_deterministic(b"m", b"", &sk).unwrap();
    let auth = cached.len() - S::HP as usize * S::N;
    assert!(cached[..auth] == fresh[..auth]);
    assert!(cached[auth..] != fresh[auth..]);
}

macro_rules! test_parameter_sets {
    ($name:ident, $test:ident) => {
        mod $name {
            use super::*;
            #[test]
            fn sha2_128s() { $test::<Sha2_128s>() }
            #[test]
            fn sha2_128f() { $test::<Sha2_128f>() }
            #[test]
            fn sha2_192s() { $test::<Sha2_192s>() }
            #[test]
            fn sha2_192f() { $test::<Sha2_192f>() }
            #[test]
            fn sha2_256s() { $test::<Sha2_256s>() }
            #[test]
            fn sha2_256f() { $test::<Sha2_256f>() }
            #[test]
            fn shake_128s() { $test::<Shake128s>() }
            #[test]
            fn shake_128f() { $test::<Shake128f>() }
            #[test]
            fn shake_192s() { $test::<Shake192s>() }
            #[test]
            fn shake_192f() { $test::<Shake192f>() }
            #[test]
            fn shake_256s() { $test::<Shake256s>() }
            #[test]
            fn shake_256f() { $test::<Shake256f>() }
        }
    };
}

test_parameter_sets!(acvp, cache_matches_acvp);
test_parameter_sets!(uncached, cache_matches_uncached);
test_parameter_sets!(layer_d2, layer_d2_caches_match_uncached);
test_parameter_sets!(hash_upstream, hash_slh_dsa_matches_upstream);
test_parameter_sets!(hash_rejects, hash_slh_dsa_rejects);
test_parameter_sets!(bad_input, byte_entry_points_reject_bad_input);
test_parameter_sets!(other_cache, cache_rejects_other_keys_and_families);
test_parameter_sets!(public_half, cache_keys_on_the_public_half);

