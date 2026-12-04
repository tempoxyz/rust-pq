import MReduction.ShakeOracle
import HashSig.SLHDSA.Security.ByteBound
import HashSig.SLHDSA.SHAKE128s.Statement.Theorems.StrongUnforgeability

/-! With the primitive bundles equal, VCVio's single-oracle SHAKE theorems apply to the SHAKE sets
as stated (no proof replay), and the SHAKE-128s statement game's internal scheme is VCVio's
'shakeRomScheme', answered here by the extracted implementation's SHAKE256. -/
namespace ShakeVCVio.Ideal
open SLHDSA SLHDSA.Security SLHDSA.Concrete OracleComp OracleSpec _root_.MLink

/-- The extracted SHAKE256 as the oracle of the SHAKE-128s statement game: the 'm'-byte output
of rust-pq's 'Spec.shake256' (the function 'ShakeSecurity.answer .s128s', at VCVio's SHAKE-128s
parameters). -/
def answer128s (x : List SLHDSA.Byte) : Bytes SHAKE128s.FIPS205.params.params.m :=
  ShakeSecurity.hash (sp x) _

theorem answer128s_toList (x : List SLHDSA.Byte) :
    (answer128s x).toList = (ShakeSecurity.answer .s128s x).toList := rfl

theorem answer128s_eq : answer128s = shakeAnswer SHAKE128s.FIPS205.params := by
  funext x
  rw [answer128s, shakeAnswer, ← ShakeVCVio.hash_eq]
  congr 1
  simp [spA]

/-- 'SHAKE128s.FIPS205.internal' (VCVio's 'shakeRomScheme') answered by the extracted SHAKE256 is
FIPS 205's internal scheme at 'shakePrimitives' with deterministic signing. -/
theorem fips205_internal_conformance :
    SHAKE128s.FIPS205.internal.map (simulateQ' (unifFwdAnswerImpl answer128s)) =
      internalAlg SHAKE128s.FIPS205.params (shakePrimitives SHAKE128s.FIPS205.params.params)
        SHAKE128s.FIPS205.deterministicRand ($ᵗ SHAKE128s.FIPS205.core.PkSeed) := by
  rw [answer128s_eq]
  exact shakeRomScheme_map_shakeAnswer_validatedParams .SLHDSA_SHAKE_128s _ _

/-! VCVio's four single-oracle bounds, used as stated ('MReduction/ShakeIdeal.lean' replayed them). -/

alias strong_bound := shakeStrongAdvantage_le_securityBound_validatedParams
alias strong_bound_hedged := shakeStrongAdvantage_le_securityBound_hedged_validatedParams
alias bound := shakeAdvantage_le_securityBound_validatedParams
alias bound_hedged := shakeAdvantage_le_securityBound_hedged_validatedParams

end ShakeVCVio.Ideal


