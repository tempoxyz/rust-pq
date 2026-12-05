import ME2E.ShakeRust
import MLink.ShakeVCVio
import HashSig.SLHDSA.SHAKE128s.Statement.Theorems.StrongUnforgeability
import HashSig.SLHDSA.SHAKE128s.Statement.Theorems.WireStrongUnforgeability

/-! # The Rust SHAKE-128s functions are VCVio's `FIPS205.scheme`, so they inherit its 127 bits

VCVio's `SLHDSA.SHAKE128s.FIPS205.scheme` is SLH-DSA-SHAKE-128s in pure mode, with deterministic
signing, over one random oracle on byte strings; `slhDsa_sufCma_127` bounds every SUF-CMA
adversary of that scheme by `q / 2^127`. Answering the oracle by SHAKE256 (`realize`) turns the
scheme's key generation, signing and verification into FIPS 205's SHAKE algorithms
(`keygen_realize`, `sign_realize`, `verify_realize`, from VCVio's conformance theorem). The
extracted Rust functions compute exactly those (`rust_keygen`, `rust_sign`, `rust_verify`):
the Rust refinement's SHAKE256 is VCVio's (`KeccakEq.shake256_eq`), so its primitive bundle is
VCVio's (`ShakeSecurity.primitives_eq`), and the byte cores transport along that equality.
`rust_shake128s_sufCma_127` states the bound and the three identities together. -/

namespace ShakeSecurity.Fips205
open SLHDSA SLHDSA.Security SLHDSA.Concrete OracleComp OracleSpec Reduction
open SLHDSA.SHAKE128s

theorem byteKeygen_transport (vp : ValidatedParams) (skSeed skPrf pkSeed : Bytes vp.params.n) :
    byteKeygen vp (ShakeSecurity.primitives vp.params) (ShakeSecurity.wireCodec vp.params) skSeed skPrf pkSeed =
      byteKeygen vp (shakePrimitives vp.params) (shakeWireCodec vp.params) skSeed skPrf pkSeed := by
  show byteKeygen vp (ShakeSecurity.ours _).prims (ShakeSecurity.ours _).codec skSeed skPrf pkSeed =
    byteKeygen vp (ShakeSecurity.theirs _).prims (ShakeSecurity.theirs _).codec skSeed skPrf pkSeed
  rw [ShakeSecurity.ours_eq]

theorem byteSignPure_transport (vp : ValidatedParams) (m ctx sk : List SLHDSA.Byte) (r : Bytes vp.params.n) :
    byteSignPure vp (ShakeSecurity.primitives vp.params) (ShakeSecurity.wireCodec vp.params) m ctx sk r =
      byteSignPure vp (shakePrimitives vp.params) (shakeWireCodec vp.params) m ctx sk r := by
  show byteSignPure vp (ShakeSecurity.ours _).prims (ShakeSecurity.ours _).codec m ctx sk r =
    byteSignPure vp (ShakeSecurity.theirs _).prims (ShakeSecurity.theirs _).codec m ctx sk r
  rw [ShakeSecurity.ours_eq]

theorem byteVerifyPure_transport (vp : ValidatedParams) (m sig ctx pk : List SLHDSA.Byte) :
    byteVerifyPure vp (ShakeSecurity.primitives vp.params) (ShakeSecurity.wireCodec vp.params) m sig ctx pk =
      byteVerifyPure vp (shakePrimitives vp.params) (shakeWireCodec vp.params) m sig ctx pk := by
  show byteVerifyPure vp (ShakeSecurity.ours _).prims (ShakeSecurity.ours _).codec m sig ctx pk =
    byteVerifyPure vp (ShakeSecurity.theirs _).prims (ShakeSecurity.theirs _).codec m sig ctx pk
  rw [ShakeSecurity.ours_eq]

/-- `FIPS205.scheme`'s random oracle answered by SHAKE256; uniform sampling passes through. -/
noncomputable def realize {α : Type} (oa : OracleComp (Game.World FIPS205.Answer) α) : ProbComp α :=
  simulateQ (unifFwdAnswerImpl (shakeAnswer FIPS205.params)) oa

theorem internal_realize : FIPS205.internal.map (simulateQ' (unifFwdAnswerImpl (shakeAnswer FIPS205.params))) =
    internalAlg FIPS205.params (shakePrimitives _) FIPS205.deterministicRand ($ᵗ FIPS205.core.PkSeed) :=
  shakeRomScheme_map_shakeAnswer_validatedParams .SLHDSA_SHAKE_128s _ _

theorem sign_realize (sk : SecretKeyCore FIPS205.core) (req : SLHDSA.SHAKE128s.Message) :
    realize (FIPS205.scheme.sign sk req) =
      pure (byteSignPure FIPS205.params (shakePrimitives _) (shakeWireCodec _) req.message req.context
        (encodeSecretKey (shakeWireCodec _) sk) sk.pkSeed) := by
  simp only [byteSignPure, decodeSecretKey_encode]
  have hs := congrArg (fun A => A.sign (FIPS205.SecretKeyCore.publicKey sk) sk) internal_realize
  simp only [SignatureAlg.map] at hs
  simp only [FIPS205.scheme, External.signPureWithRandomizer]
  cases h : External.encodePureMessage req.context req.message with
  | error e => simp [realize]; rfl
  | ok msg =>
    simp only [realize, simulateQ_map]
    rw [congrFun hs msg]
    simp only [internalAlg, FIPS205.deterministicRand, FIPS205.SecretKeyCore.publicKey]
    rfl

theorem verify_realize (pk : PublicKeyCore FIPS205.core) (req : SLHDSA.SHAKE128s.Message)
    (sig : List SLHDSA.Byte) :
    realize (FIPS205.scheme.verify pk req sig) =
      pure (byteVerifyPure FIPS205.params (shakePrimitives _) (shakeWireCodec _) req.message sig req.context
        (encodePublicKey (shakeWireCodec _) pk)) := by
  rw [byteVerifyPure_encode]
  have hv := congrArg (fun A => A.verify pk) internal_realize
  simp only [SignatureAlg.map] at hv
  simp only [FIPS205.scheme, External.verifyPure]
  cases h : External.encodePureMessage req.context req.message with
  | error e => cases decodeSignature FIPS205.params (shakeWireCodec _) sig <;> simp [realize]
  | ok msg =>
    cases decodeSignature FIPS205.params (shakeWireCodec _) sig with
    | error e => simp [realize]
    | ok s =>
      simp only [realize]
      rw [congrFun (congrFun hv msg) s]
      rfl

theorem keygen_realize : realize FIPS205.scheme.keygen = (do
    let pkSeed ← $ᵗ FIPS205.core.PkSeed
    let skSeed ← $ᵗ (shakePrimitives FIPS205.params.params).SkSeed
    let skPrf ← $ᵗ (shakePrimitives FIPS205.params.params).SkPrf
    let keys := GeneralScheme.keygenInternal FIPS205.params (shakePrimitives _) skSeed skPrf pkSeed
    pure (keys.2, keys.1)) := by
  have hk := congrArg (fun A => A.keygen) internal_realize
  simp only [SignatureAlg.map] at hk
  simp only [FIPS205.scheme, realize, simulateQ_map]
  rw [hk]
  simp only [internalAlg, map_bind, map_pure]

section Rust
open Aeneas Aeneas.Std Result MLink slhdsa ME2E ShakeSecurity.Rust

/-- **Rust pure signing is `FIPS205.scheme`'s signing with SHAKE256 as its oracle.** On a secret
key that encodes `k`, with `opt_rand = PK.seed` (deterministic signing), the extracted
`slh_sign` at SLH-DSA-SHAKE-128s returns what the scheme's signer returns once its random oracle
is answered by SHAKE256. -/
theorem rust_sign (m ctx sk : Slice U8) (rand : Array U8 (width .s128s))
    (k : SecretKeyCore FIPS205.core) (hk : wire sk.val = encodeSecretKey (shakeWireCodec _) k)
    (hr : node .s128s rand = k.pkSeed) (hs : sk.length = 4 * (width .s128s).val)
    (hm : Room m.length (msgSlack (width .s128s).val + 257)) :
    shake.slh.slh_sign (rustParams .s128s) m ctx sk rand ⦃ r =>
      realize (FIPS205.scheme.sign k { message := wire m.val, context := wire ctx.val }) =
        pure (r.map fun v => wire v.val) ⦄ := by
  apply WP.spec_mono (signPure .s128s m ctx sk rand hs hm)
  intro r h
  rw [sign_realize, h, byteSignPure_transport]
  simp only [hk, hr]
  rfl

/-- **Rust pure verification is `FIPS205.scheme`'s verification with SHAKE256 as its oracle.** -/
theorem rust_verify (m sig ctx pk : Slice U8) (k : PublicKeyCore FIPS205.core)
    (hk : wire pk.val = encodePublicKey (shakeWireCodec _) k) (hp : pk.length = 2 * (width .s128s).val)
    (hm : Room m.length (msgSlack (width .s128s).val + 257)) :
    shake.slh.slh_verify (width .s128s) (rustParams .s128s) m sig ctx pk ⦃ b =>
      realize (FIPS205.scheme.verify k { message := wire m.val, context := wire ctx.val } (wire sig.val)) =
        pure b ⦄ := by
  apply WP.spec_mono (verifyPure .s128s m sig ctx pk hp hm)
  intro b h
  rw [verify_realize, h, byteVerifyPure_transport, hk]
  rfl

/-- **Rust key generation is `FIPS205.scheme`'s key generation on the same seeds.** The scheme
draws the three seeds uniformly (`keygen_realize`) and returns `keygenInternal` of them; the
extracted `slh_keygen_internal` returns the encodings of that key pair. -/
theorem rust_keygen (skSeed skPrf pkSeed : Array U8 (width .s128s)) (sk pk : Slice U8)
    (hs : sk.length = 4 * (width .s128s).val) (hp : pk.length = 2 * (width .s128s).val) :
    shake.slh.slh_keygen_internal (rustParams .s128s) skSeed skPrf pkSeed sk pk ⦃ r =>
      let keys := GeneralScheme.keygenInternal FIPS205.params (shakePrimitives _)
        (node .s128s skSeed) (node .s128s skPrf) (node .s128s pkSeed)
      (wire r.2.val, wire r.1.val) =
        (encodePublicKey (shakeWireCodec _) keys.1, encodeSecretKey (shakeWireCodec _) keys.2) ⦄ := by
  apply WP.spec_mono (keygen .s128s skSeed skPrf pkSeed sk pk hs hp)
  intro r h
  rw [h, byteKeygen_transport]
  rfl

/-- **SLH-DSA-SHAKE-128s in Rust: 127-bit SUF-CMA in the random-oracle model.** VCVio's
`FIPS205.scheme` (pure mode, deterministic signing, SHAKE256 one random oracle on byte strings)
has every SUF-CMA adversary's advantage at most `q / 2^127` within the signing limit; with its
oracle answered by SHAKE256, its key generation draws the three seeds uniformly and runs
`keygenInternal`, which is what the extracted key generation returns on those seeds; and the
extracted pure signing (with `opt_rand = PK.seed`) and verification return what the scheme's
signer and verifier return on the keys they are given. -/
theorem rust_shake128s_sufCma_127 :
    Game.HasSecurityBits FIPS205.scheme Game.adversaryWork 127 ∧
    realize FIPS205.scheme.keygen = (do
      let pkSeed ← $ᵗ FIPS205.core.PkSeed
      let skSeed ← $ᵗ (shakePrimitives FIPS205.params.params).SkSeed
      let skPrf ← $ᵗ (shakePrimitives FIPS205.params.params).SkPrf
      let keys := GeneralScheme.keygenInternal FIPS205.params (shakePrimitives _) skSeed skPrf pkSeed
      pure (keys.2, keys.1)) ∧
    (∀ (skSeed skPrf pkSeed : Array U8 (width .s128s)) (sk pk : Slice U8),
      sk.length = 4 * (width .s128s).val → pk.length = 2 * (width .s128s).val →
      shake.slh.slh_keygen_internal (rustParams .s128s) skSeed skPrf pkSeed sk pk ⦃ r =>
        let keys := GeneralScheme.keygenInternal FIPS205.params (shakePrimitives _)
          (node .s128s skSeed) (node .s128s skPrf) (node .s128s pkSeed)
        (wire r.2.val, wire r.1.val) =
          (encodePublicKey (shakeWireCodec _) keys.1, encodeSecretKey (shakeWireCodec _) keys.2) ⦄) ∧
    (∀ (m ctx sk : Slice U8) (rand : Array U8 (width .s128s)) (k : SecretKeyCore FIPS205.core),
      wire sk.val = encodeSecretKey (shakeWireCodec _) k → node .s128s rand = k.pkSeed →
      sk.length = 4 * (width .s128s).val → Room m.length (msgSlack (width .s128s).val + 257) →
      shake.slh.slh_sign (rustParams .s128s) m ctx sk rand ⦃ r =>
        realize (FIPS205.scheme.sign k { message := wire m.val, context := wire ctx.val }) =
          pure (r.map fun v => wire v.val) ⦄) ∧
    (∀ (m sig ctx pk : Slice U8) (k : PublicKeyCore FIPS205.core),
      wire pk.val = encodePublicKey (shakeWireCodec _) k → pk.length = 2 * (width .s128s).val →
      Room m.length (msgSlack (width .s128s).val + 257) →
      shake.slh.slh_verify (width .s128s) (rustParams .s128s) m sig ctx pk ⦃ b =>
        realize (FIPS205.scheme.verify k { message := wire m.val, context := wire ctx.val }
          (wire sig.val)) = pure b ⦄) :=
  ⟨slhDsa_sufCma_127, keygen_realize, rust_keygen, rust_sign, rust_verify⟩

end Rust

end ShakeSecurity.Fips205
