import ShakeVCVio.Ideal
import ShakeVCVio.Rust

/-! SHAKE-128s in pure mode: the extracted signer and verifier against
'SLHDSA.SHAKE128s.FIPS205.scheme', the scheme of 'slhDsa_sufCma_127', with its one random oracle
answered by the extracted SHAKE256. Signing is deterministic ('opt_rand = PK.seed'). -/
namespace ShakeVCVio.Pure
open SLHDSA SLHDSA.Security SLHDSA.Concrete SLHDSA.SHAKE128s OracleComp OracleSpec Reduction

/-- VCVio's SHAKE256 bundle and wire codec at the SHAKE-128s parameters. -/
abbrev P := shakePrimitives FIPS205.params.params
abbrev C := shakeWireCodec FIPS205.params.params

/-- The random oracle answered by the extracted SHAKE256 (equal to VCVio's 'shakeAnswer'). -/
noncomputable abbrev impl := unifFwdAnswerImpl Ideal.answer128s

theorem internal_sign (pk : PublicKeyCore FIPS205.core) (sk : SecretKeyCore FIPS205.core)
    (msg : List SLHDSA.Byte) :
    simulateQ' impl (FIPS205.internal.sign pk sk msg) =
      pure (GeneralScheme.signInternal FIPS205.params P msg sk (shakeRandomizerOfPkSeed _ pk.pkSeed)) := by
  have h := congrArg (fun A => A.sign pk sk msg) Ideal.fips205_internal_conformance
  simp only [SignatureAlg.map_sign] at h
  rw [simulateQ'_apply, h]
  simp [internalAlg, FIPS205.deterministicRand]
  rfl

theorem internal_verify (pk : PublicKeyCore FIPS205.core) (msg : List SLHDSA.Byte)
    (sig : GeneralScheme.SignatureCore FIPS205.params FIPS205.core) :
    simulateQ' impl (FIPS205.internal.verify pk msg sig) =
      pure (GeneralScheme.verifyInternal FIPS205.params P msg sig pk) := by
  have h := congrArg (fun A => A.verify pk msg sig) Ideal.fips205_internal_conformance
  simp only [SignatureAlg.map_verify] at h
  rw [simulateQ'_apply, h]
  rfl

/-- Key generation of the statement scheme, its oracle answered by SHAKE256. -/
theorem keygen_eq :
    simulateQ' impl FIPS205.scheme.keygen =
      (fun keys => (keys.2, keys.1)) <$>
        (internalAlg FIPS205.params P FIPS205.deterministicRand ($ᵗ FIPS205.core.PkSeed)).keygen := by
  have h := congrArg (fun A => A.keygen) Ideal.fips205_internal_conformance
  simp only [SignatureAlg.map_keygen] at h
  rw [← h]
  simp only [FIPS205.scheme, simulateQ_map]

/-- **Pure signing.** The statement scheme's signer, its oracle answered by SHAKE256, is the
byte-level pure signer at the encoded secret key with randomizer 'PK.seed'. -/
theorem sign_eq (sk : SecretKeyCore FIPS205.core) (req : Message) :
    simulateQ' impl (FIPS205.scheme.sign sk req) =
      pure (byteSignPure FIPS205.params P C req.message req.context (encodeSecretKey C sk) (shakeRandomizerOfPkSeed _ sk.pkSeed)) := by
  simp only [FIPS205.scheme, byteSignPure, decodeSecretKey_encode, External.signPureWithRandomizer]
  cases henc : External.encodePureMessage req.context req.message with
  | error e => simp [henc]; rfl
  | ok msg =>
    simp only [henc]
    rw [simulateQ_map, ← simulateQ'_apply, internal_sign]
    simp [FIPS205.SecretKeyCore.publicKey]
    exact ⟨_, rfl, rfl⟩

/-- **Pure verification.** -/
theorem verify_eq (pk : PublicKeyCore FIPS205.core) (req : Message) (sig : List UInt8) :
    simulateQ' impl (FIPS205.scheme.verify pk req sig) =
      pure (byteVerifyPure FIPS205.params P C req.message sig req.context (encodePublicKey C pk)) := by
  simp only [FIPS205.scheme, byteVerifyPure, decodePublicKey_encode, External.verifyPure]
  cases henc : External.encodePureMessage req.context req.message with
  | error e =>
    cases decodeSignature FIPS205.params C sig <;> simp [henc]
  | ok msg =>
    cases hd : decodeSignature FIPS205.params C sig with
    | error e => simp [henc, hd]
    | ok s =>
      simp only [henc, hd]
      rw [← simulateQ'_apply, internal_verify]

end ShakeVCVio.Pure

namespace ShakeVCVio.Pure
open Aeneas Aeneas.Std Result slhdsa SLHDSA SLHDSA.Security SLHDSA.Concrete SLHDSA.SHAKE128s
  OracleComp OracleSpec Reduction ME2E ShakeSecurity.Rust

/-- **The extracted SHAKE-128s pure signer is the signer of 'slhDsa_sufCma_127''s scheme.** For a
secret key that encodes 'sk', signing with 'opt_rand = PK.seed' returns exactly what the
statement scheme's signer returns once its oracle is answered by SHAKE256. -/
theorem rust_sign (m ctx skb : Slice U8) (rand : Array U8 (width .s128s))
    (sk : SecretKeyCore FIPS205.core) (hsk : wire skb.val = encodeSecretKey C sk)
    (hr : node .s128s rand = sk.pkSeed)
    (hs : skb.length = 4 * (width .s128s).val)
    (hm : Room m.length (msgSlack (width .s128s).val + 257)) :
    shake.slh.slh_sign (rustParams .s128s) m ctx skb rand ⦃ r =>
      pure (r.map (fun v => wire v.val)) =
        simulateQ' impl (FIPS205.scheme.sign sk ⟨wire m.val, wire ctx.val⟩) ⦄ := by
  apply WP.spec_mono (ShakeVCVio.Rust.signPure .s128s m ctx skb rand hs hm)
  intro r h
  rw [h, sign_eq, hsk, hr]
  rfl

/-- **The extracted SHAKE-128s pure verifier is the verifier of 'slhDsa_sufCma_127''s scheme.** -/
theorem rust_verify (m sig ctx pkb : Slice U8) (pk : PublicKeyCore FIPS205.core)
    (hpk : wire pkb.val = encodePublicKey C pk)
    (hp : pkb.length = 2 * (width .s128s).val)
    (hm : Room m.length (msgSlack (width .s128s).val + 257)) :
    shake.slh.slh_verify (width .s128s) (rustParams .s128s) m sig ctx pkb ⦃ b =>
      pure b = simulateQ' impl (FIPS205.scheme.verify pk ⟨wire m.val, wire ctx.val⟩ (wire sig.val)) ⦄ := by
  apply WP.spec_mono (ShakeVCVio.Rust.verifyPure .s128s m sig ctx pkb hp hm)
  intro b h
  rw [h, verify_eq, hpk]
  rfl

end ShakeVCVio.Pure





