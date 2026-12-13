import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Kg16Specs
import Harness.Sha2.Xpk16Spec
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16 Harness.Sha2.Chunks
arm64_proof_prelude

/-- All secret-key blocks after the variable-length signing chains.
The first counter array is the read-only zero table, the second the caller's digits. -/
def chainSign (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) :=
  chainOut (seedSt pk) (skRes (seedSt pk) layer tree 0#32 kp sk) zerosL (words (Shake.WDig16.wdig msg)) 35

def signedBlock (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (c : Nat) :=
  citer (seedSt pk) (shortBlk (adc layer tree 0#32 kp (BitVec.ofNat 32 c) 0#32)
    (prfV (seedSt pk) layer tree kp sk c)) 0 (Shake.WDig16.wdig msg)[c]!

/-- Bytes 22..22+n of each 64-byte result block, in chain order. -/
def wotsBytes (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) :=
  (List.range 35).flatMap fun i => ((Spec.SHA256.blockAt (chainSign pk sk msg layer tree kp) i).drop 22).take 16

theorem signedBlock_len (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (c : Nat) :
    (signedBlock pk sk msg layer tree kp c).length = 64 :=
  (Xpk16.chain_val _ _ _ (prfV_length ..) _ _).1

theorem chain_form (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hmsg : msg.length = 16) :
    chainSign pk sk msg layer tree kp = (List.range 35).flatMap (signedBlock pk sk msg layer tree kp) := by
  unfold chainSign chainOut skRes
  apply flatMap_range_congr
  intro c hc
  have hd : c < (Shake.WDig16.wdig msg).length := by rw [Shake.Xpk16.wdig_length _ hmsg]; exact hc
  rw [blockAt_flatMap _ (fun _ => shortBlk_adc_length _ _ _ _ _ _ _ (prfV_length ..)) _ _ hc,
      digit _ _ hd (Shake.Xpk16.wdig_lt msg c hd),zerosL,getD_rep _ _ (by omega)]
  rfl

theorem chain_len (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hmsg : msg.length = 16) : (chainSign pk sk msg layer tree kp).length = 2240 := by
  rw [chain_form _ _ _ _ _ _ hmsg]
  exact flatMap_length64 _ (signedBlock_len pk sk msg layer tree kp) 35

theorem signature_eq (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 16) (hl : p.lgw = 4)
    (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hpk : pk.length = 16) (hsk : sk.length = 16) (hmsg : msg.length = 16)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat) :
    wotsBytes pk sk msg layer tree kp = Spec.wotsSign p msg sk pk
      {adrs.setTypeAndClear Spec.WOTS_HASH with keypair := kp.toNat} := by
  rw [wotsBytes, chain_form _ _ _ _ _ _ hmsg,Spec.wotsSign]
  simp only [len35 p hn hl, Shake.WDig16.wotsDigits_eq p hn hl msg hmsg]
  apply flatMap_range_congr
  intro c hc
  have hc' := ofNat_toNat32 c (by omega)
  rw [blockAt_flatMap _ (signedBlock_len pk sk msg layer tree kp) _ _ hc,
    signedBlock,adc,(Xpk16.chain_val _ _ _ (prfV_length ..) _ _).2, Nat.sub_zero,Spec.chain]
  rw [PRF_eq p hf hn _ _ _ hpk hsk]
  have hA : toSpec layer tree 5#32 kp (BitVec.ofNat 32 c) 0#32 =
      { Spec.wotsSkAdrs {adrs.setTypeAndClear Spec.WOTS_HASH with keypair := kp.toNat}
        with word2 := c } := by
    simp [toSpec,Spec.wotsSkAdrs,Spec.Adrs.setTypeAndClear,Spec.WOTS_PRF,hla,htr,hc']
  rw [prfV,skBlk,adc,hA]
  symm
  refine foldl_inv (fun y => y.length = 16) _ _ (fun y j hy => ?_)
    (fun y j _ => trunc16_length _ (Kg16.compress_length _ _)) _ _ (trunc16_length _ (Kg16.compress_length _ _))
  rw [F_eq p hf hn _ _ _ hpk hy]
  simp only [toSpec,Spec.Adrs.setTypeAndClear,Spec.WOTS_HASH,hla,htr,hc'];rfl

end Harness.Sha2.Sign16
