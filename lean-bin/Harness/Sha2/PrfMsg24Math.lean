import Harness.Sha2.PrfMsg24Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Kg24Ref
import Harness.Sha2.Kg24Math
import Harness.Sha2.Kg16Math
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg24
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

/-- ipad or opad, including the key block's zero extension. -/
def mask (b : BitVec 8) (key : List (BitVec 8)) : List (BitVec 8) :=
  key.map (· ^^^ b) ++ List.replicate 104 b

theorem mask_len (key : List (BitVec 8)) (hk : key.length = 24) (b : BitVec 8) :
    (mask b key).length = 128 := by simp [mask,hk]

def lastBlock (d : List (BitVec 8)) : List (BitVec 8) :=
  d ++ ([128#8] ++ List.replicate 61 0#8 ++ [6#8,0#8])

theorem last_len (d : List (BitVec 8)) (hd : d.length = 64) : (lastBlock d).length = 128 := by
  simp [lastBlock,hd]

theorem finishPad (d : List (BitVec 8)) (hd : d.length = 64) :
    SF.padFrom 128 d = lastBlock d := by
  unfold SF.padFrom lastBlock
  rw [hd]
  simp only [List.append_assoc]
  congr 1

theorem inner_len (key input : List (BitVec 8)) :
    (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input).length = 64 := by
  unfold SF.sha512From
  rw [Kg24.digest512_length,
    SF.foldB_length _ _ (SF.compress_length _ _)]

theorem result (key input : List (BitVec 8)) (hk : key.length = 24) :
    (Spec.hmacSha512 key input).take 24 = ((SF.digest (Spec.SHA512.compress (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)) (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input)))).take 24) := by
  unfold Spec.hmacSha512
  rw [ite_eq_right (by omega : ¬ key.length > 128)]
  simp only [List.map_append,List.map_replicate,BitVec.zero_xor,hk, Nat.reduceSub]
  change (Spec.sha512 ((mask 0x5c#8 key) ++ Spec.sha512 ((mask 0x36#8 key) ++ input))).take 24 = _
  rw [KgWide.sha512_seed _ _ (mask_len _ hk _),
      KgWide.sha512_seed _ _ (mask_len _ hk _),
      KgWide.sha512From_one _ _ _ (by rw [finishPad _ (inner_len key input),last_len _ (inner_len key input)]),
      finishPad _ (inner_len key input)]

theorem reference (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 24)
    (key rand msg : List (BitVec 8)) (hk : key.length = 24) :
    ((SF.digest (Spec.SHA512.compress (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)) (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 (rand ++ msg))))).take 24) = Spec.PRFmsg p key rand msg := by
  rw [← result key _ hk,Spec.PRFmsg,hf,hn];rfl

end Harness.Sha2.PrfMsg24
