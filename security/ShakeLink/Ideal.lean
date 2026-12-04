import ShakeLink.Primitives
import HashSig.SLHDSA.Security.ByteBound
import HashSig.SLHDSA.SHAKE128s.Statement.Theorems.StrongUnforgeability

/-! With the primitive bundles equal, VCVio's single-oracle SHAKE theorems apply to rust-pq's SHAKE
sets as stated, with no proof replay, and oracle conformance holds on VCVio's own
'shakeRomScheme'. -/
namespace ShakeLink.Ideal
open SLHDSA SLHDSA.Security SLHDSA.Concrete OracleComp OracleSpec MLink

/-- rust-pq's oracle answer ('ShakeSecurity.answer' in 'MReduction/ShakeOracle.lean', same body):
the 'm'-byte output of rust-pq's 'Spec.shake256'. -/
def answer (S : Sha2Set) (x : List Byte) : Bytes S.vp.params.m := ShakeSecurity.hash (sp x) S.vp.params.m

/-- rust-pq's SHAKE256 oracle answer is VCVio's 'shakeAnswer'. -/
theorem answer_eq (S : Sha2Set) : answer S = shakeAnswer S.vp := by
  funext x
  rw [answer, shakeAnswer, ← hash_eq]
  congr 1
  simp [spA]

/-- **Oracle conformance on VCVio's original scheme.** Answering the single random oracle of
VCVio's 'shakeRomScheme' with rust-pq's executable SHAKE256 gives FIPS 205's internal algorithms
at VCVio's 'shakePrimitives', which are rust-pq's 'ShakeSecurity.prims S' ('prims_eq'). -/
theorem oracle_conformance (S : Sha2Set)
    (optRand : PublicKeyCore (shakeCore S.vp) → ProbComp (shakeCore S.vp).Y)
    (pkSeedDist : ProbComp (shakeCore S.vp).PkSeed) :
    (shakeRomScheme S.vp optRand pkSeedDist).map (simulateQ' (unifFwdAnswerImpl (answer S))) =
      internalAlg S.vp (shakePrimitives S.vp.params) optRand pkSeedDist := by
  rw [answer_eq]
  exact shakeRomScheme_map_shakeAnswer_of_le (by cases S <;> decide) optRand pkSeedDist

/-- The SHAKE-128s statement game: 'FIPS205.internal' is VCVio's 'shakeRomScheme' itself, so its
oracle answered by rust-pq's SHAKE256 is the concrete internal scheme at rust-pq's bundle. -/
theorem fips205_internal_conformance :
    SHAKE128s.FIPS205.internal.map (simulateQ' (unifFwdAnswerImpl (answer .s128s))) =
      internalAlg SHAKE128s.FIPS205.params (shakePrimitives SHAKE128s.FIPS205.params.params)
        SHAKE128s.FIPS205.deterministicRand ($ᵗ SHAKE128s.FIPS205.core.PkSeed) :=
  oracle_conformance .s128s _ _

/-! VCVio's four single-oracle bounds, used as stated (what 'MReduction/ShakeIdeal.lean' replays). -/

alias strong_bound := shakeStrongAdvantage_le_securityBound_validatedParams
alias strong_bound_hedged := shakeStrongAdvantage_le_securityBound_hedged_validatedParams
alias bound := shakeAdvantage_le_securityBound_validatedParams
alias bound_hedged := shakeAdvantage_le_securityBound_hedged_validatedParams

end ShakeLink.Ideal

#print axioms ShakeLink.shake256_eq
#print axioms ShakeLink.primitives_eq
#print axioms ShakeLink.Ideal.answer_eq
#print axioms ShakeLink.Ideal.oracle_conformance
#print axioms ShakeLink.Ideal.fips205_internal_conformance


