//! Release probe binary that instantiates `slh_dsa::SigningKey<P>::eq` for
//! all twelve FIPS 205 parameter sets so `ci_disasm_gate.py` inspects the
//! emitted machine code of every monomorphized compat comparator.

use core::hint::black_box;
use slh_dsa::{
    ParameterSet, Sha2_128f, Sha2_128s, Sha2_192f, Sha2_192s, Sha2_256f, Sha2_256s, Shake128f,
    Shake128s, Shake192f, Shake192s, Shake256f, Shake256s, SigningKey,
};

macro_rules! probe_set {
    ($fn_name:ident, $param:ty) => {
        #[inline(never)]
        #[no_mangle]
        pub extern "Rust" fn $fn_name(a: &SigningKey<$param>, b: &SigningKey<$param>) -> bool {
            a == b
        }
    };
}

probe_set!(probe_compat_signing_key_eq_sha2_128s, Sha2_128s);
probe_set!(probe_compat_signing_key_eq_sha2_128f, Sha2_128f);
probe_set!(probe_compat_signing_key_eq_sha2_192s, Sha2_192s);
probe_set!(probe_compat_signing_key_eq_sha2_192f, Sha2_192f);
probe_set!(probe_compat_signing_key_eq_sha2_256s, Sha2_256s);
probe_set!(probe_compat_signing_key_eq_sha2_256f, Sha2_256f);
probe_set!(probe_compat_signing_key_eq_shake_128s, Shake128s);
probe_set!(probe_compat_signing_key_eq_shake_128f, Shake128f);
probe_set!(probe_compat_signing_key_eq_shake_192s, Shake192s);
probe_set!(probe_compat_signing_key_eq_shake_192f, Shake192f);
probe_set!(probe_compat_signing_key_eq_shake_256s, Shake256s);
probe_set!(probe_compat_signing_key_eq_shake_256f, Shake256f);

fn run_one<P: ParameterSet>(
    f: extern "Rust" fn(&SigningKey<P>, &SigningKey<P>) -> bool,
    k: SigningKey<P>,
) -> bool {
    let other = black_box(k.clone());
    black_box(f(black_box(&k), &other))
}

fn main() {
    let s16 = [0x11u8; 16];
    let p16 = [0x22u8; 16];
    let k16 = [0x33u8; 16];
    let s24 = [0x11u8; 24];
    let p24 = [0x22u8; 24];
    let k24 = [0x33u8; 24];
    let s32 = [0x11u8; 32];
    let p32 = [0x22u8; 32];
    let k32 = [0x33u8; 32];

    let mut acc = true;
    acc &= run_one(probe_compat_signing_key_eq_sha2_128s, SigningKey::<Sha2_128s>::slh_keygen_internal(&s16, &p16, &k16));
    acc &= run_one(probe_compat_signing_key_eq_sha2_128f, SigningKey::<Sha2_128f>::slh_keygen_internal(&s16, &p16, &k16));
    acc &= run_one(probe_compat_signing_key_eq_sha2_192s, SigningKey::<Sha2_192s>::slh_keygen_internal(&s24, &p24, &k24));
    acc &= run_one(probe_compat_signing_key_eq_sha2_192f, SigningKey::<Sha2_192f>::slh_keygen_internal(&s24, &p24, &k24));
    acc &= run_one(probe_compat_signing_key_eq_sha2_256s, SigningKey::<Sha2_256s>::slh_keygen_internal(&s32, &p32, &k32));
    acc &= run_one(probe_compat_signing_key_eq_sha2_256f, SigningKey::<Sha2_256f>::slh_keygen_internal(&s32, &p32, &k32));
    acc &= run_one(probe_compat_signing_key_eq_shake_128s, SigningKey::<Shake128s>::slh_keygen_internal(&s16, &p16, &k16));
    acc &= run_one(probe_compat_signing_key_eq_shake_128f, SigningKey::<Shake128f>::slh_keygen_internal(&s16, &p16, &k16));
    acc &= run_one(probe_compat_signing_key_eq_shake_192s, SigningKey::<Shake192s>::slh_keygen_internal(&s24, &p24, &k24));
    acc &= run_one(probe_compat_signing_key_eq_shake_192f, SigningKey::<Shake192f>::slh_keygen_internal(&s24, &p24, &k24));
    acc &= run_one(probe_compat_signing_key_eq_shake_256s, SigningKey::<Shake256s>::slh_keygen_internal(&s32, &p32, &k32));
    acc &= run_one(probe_compat_signing_key_eq_shake_256f, SigningKey::<Shake256f>::slh_keygen_internal(&s32, &p32, &k32));
    assert!(acc);
}
