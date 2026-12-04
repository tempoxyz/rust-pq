import MReduction.Shake
import ShakeVCVio.Primitives
import HashSig.SLHDSA.Security.ByteModel
import HashSig.SLHDSA.Security.RomConformance

/-! The single-oracle model's byte layouts use precisely the extracted implementation's
SHAKE256. All shorter outputs are prefixes of the same XOF stream. With
'ShakeVCVio.primitives_eq' the oracle answer is VCVio's 'shakeAnswer', so conformance is stated on
VCVio's own 'shakeRomScheme'. -/
namespace ShakeSecurity
set_option maxHeartbeats 800000
open SLHDSA SLHDSA.Security SLHDSA.Concrete OracleComp OracleSpec MLink

private theorem squeeze_prefix (a : Spec.Keccak.State) (pos n m : Nat) (h : n ≤ m) :
    (Spec.Keccak.squeeze a pos m).take n = Spec.Keccak.squeeze a pos n := by
  induction n generalizing a pos m with
  | zero => rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => simp only [Spec.Keccak.squeeze, List.take_succ_cons]; congr 1; exact ih _ _ _ (by omega)

def answer (S : Sha2Set) (x : List Byte) := hash (sp x) S.vp.params.m

private theorem hashPrefix (S : Sha2Set) (x : List Byte) :
    prefixBytes S.vp.params.n (answer S x) = hash (sp x) S.vp.params.n := by
  have h : S.vp.params.n ≤ S.vp.params.m := by cases S <;> decide
  apply Vector.toList_inj.mp
  rw [toList_prefixBytes_of_le h]
  change (cv (Spec.shake256 (sp x) S.vp.params.m)).take _ = cv (Spec.shake256 _ _)
  unfold cv
  rw [← List.map_take]
  exact congrArg _ (squeeze_prefix _ _ _ _ h)

private theorem flatten_nodes {n : Nat} (xs : List (Bytes n)) :
    sp (xs.map Vector.toList).flatten = nds xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change sp (x.toList ++ (xs.map Vector.toList).flatten) = nd x ++ nds xs
    rw [sp_append, ih]
    rfl

theorem thash_layout (S : Sha2Set) (pk : S.Node) (key : Bytes 32) (xs : List S.Node) :
    prefixBytes S.vp.params.n (answer S (pk.toList ++ key.toList ++ (xs.map Vector.toList).flatten)) =
      (prims S).Thash pk key xs := by
  rw [hashPrefix]
  apply congrArg (fun b => hash b _)
  rw [sp_append, sp_append, flatten_nodes]
  rfl

theorem hmsg_layout (S : Sha2Set) (r pk root : S.Node) (msg : List Byte) :
    answer S (r.toList ++ pk.toList ++ root.toList ++ msg) = (prims S).Hmsg r pk root msg := by
  apply congrArg (fun b => hash b _)
  simp only [sp_append]
  rfl

theorem prfmsg_layout (S : Sha2Set) (sk rand : S.Node) (msg : List Byte) :
    prefixBytes S.vp.params.n (answer S (sk.toList ++ rand.toList ++ msg)) =
      (prims S).PRFmsg sk rand msg := by
  rw [hashPrefix]
  apply congrArg (fun b => hash b _)
  simp only [sp_append]
  rfl

/-- The extracted implementation's SHAKE256 oracle answer is VCVio's 'shakeAnswer'. -/
theorem answer_eq (S : Sha2Set) : answer S = shakeAnswer S.vp := by
  funext x
  rw [answer, shakeAnswer, ← ShakeVCVio.hash_eq]
  congr 1
  simp [spA]

theorem answer_layout (S : Sha2Set) :
    unifFwdAnswerImpl (answer S) ∘ₛ encImpl S.vp =
      unifFwdAnswerImpl (romAnswer (shakePrimitives S.vp.params)) := by
  rw [answer_eq]
  exact unifFwdAnswerImpl_shakeAnswer_compose_encImpl_of_le (by cases S <;> decide)

/-- **Oracle conformance on VCVio's 'shakeRomScheme'.** Answering its single random oracle with
the extracted implementation's SHAKE256 gives FIPS 205's internal algorithms at
'shakePrimitives', which equal 'prims S' ('ShakeVCVio.prims_eq'). -/
theorem oracle_conformance (S : Sha2Set)
    (optRand : PublicKeyCore (shakeCore S.vp) → ProbComp (shakeCore S.vp).Y)
    (pkSeedDist : ProbComp (shakeCore S.vp).PkSeed) :
    (shakeRomScheme S.vp optRand pkSeedDist).map (simulateQ' (unifFwdAnswerImpl (answer S))) =
      internalAlg S.vp (shakePrimitives S.vp.params) optRand pkSeedDist := by
  rw [answer_eq]
  exact shakeRomScheme_map_shakeAnswer_of_le (by cases S <;> decide) optRand pkSeedDist

end ShakeSecurity

