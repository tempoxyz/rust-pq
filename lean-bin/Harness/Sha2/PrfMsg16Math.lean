import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Kg16Math
import Harness.Sha2.Kg16Math
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

/-- ipad or opad, including the key block's zero extension. -/
def mask (b : BitVec 8) (key : List (BitVec 8)) : List (BitVec 8) :=
  key.map (· ^^^ b) ++ List.replicate 48 b

theorem mask_len (key : List (BitVec 8)) (hk : key.length = 16) (b : BitVec 8) :
    (mask b key).length = 64 := by simp [mask,hk]

def lastBlock (d : List (BitVec 8)) : List (BitVec 8) :=
  d ++ ([128#8] ++ List.replicate 29 0#8 ++ [3#8,0#8])

theorem last_len (d : List (BitVec 8)) (hd : d.length = 32) : (lastBlock d).length = 64 := by
  simp [lastBlock,hd]

theorem finishPad (d : List (BitVec 8)) (hd : d.length = 32) :
    SF256.padFrom 64 d = lastBlock d := by
  unfold SF256.padFrom lastBlock
  rw [hd]
  simp only [List.append_assoc]
  congr 1

theorem inner_len (key input : List (BitVec 8)) :
    (SF256.sha256From (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x36#8 key)) 64 input).length = 32 := by
  unfold SF256.sha256From
  rw [Kg16.digest_length,
    SF256.foldB_length _ _ (SF256.compress_length _ _)]

theorem result (key input : List (BitVec 8)) (hk : key.length = 16) :
    (Spec.hmacSha256 key input).take 16 = ((SF256.digest (Spec.SHA256.compress (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x5c#8 key)) (lastBlock (SF256.sha256From (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x36#8 key)) 64 input)))).take 16) := by
  unfold Spec.hmacSha256
  rw [ite_eq_right (by omega : ¬ key.length > 64)]
  simp only [List.map_append,List.map_replicate,BitVec.zero_xor,hk, Nat.reduceSub]
  change (Spec.sha256 ((mask 0x5c#8 key) ++ Spec.sha256 ((mask 0x36#8 key) ++ input))).take 16 = _
  rw [Kg16.sha256_seed _ _ (mask_len _ hk _),
      Kg16.sha256_seed _ _ (mask_len _ hk _),
      Kg16.sha256From_one _ _ _ (by rw [finishPad _ (inner_len key input),last_len _ (inner_len key input)]),
      finishPad _ (inner_len key input)]

theorem reference (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 16)
    (key rand msg : List (BitVec 8)) (hk : key.length = 16) :
    ((SF256.digest (Spec.SHA256.compress (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x5c#8 key)) (lastBlock (SF256.sha256From (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x36#8 key)) 64 (rand ++ msg))))).take 16) = Spec.PRFmsg p key rand msg := by
  rw [← result key _ hk,Spec.PRFmsg,hf,hn];rfl

end Harness.Sha2.PrfMsg16
