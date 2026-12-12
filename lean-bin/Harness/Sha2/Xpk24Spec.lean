import Harness.Sha2.Xpk24Base
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Chunks
arm64_proof_prelude

def runBlock (pk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig msg : List (BitVec 8)) (c : Nat) :=
  citer (seedSt pk) (sigBlock layer tree kp sig c) (digits msg)[c]! 15

theorem run_len (pk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig msg : List (BitVec 8)) (hs : 1224 ≤ sig.length) (c : Nat) (hc : c < 51) :
    (runBlock pk layer tree kp sig msg c).length = 64 :=
  (chain_val _ _ _ (chunk_length sig hs c hc) _ _).1

theorem run_eq (pk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig msg : List (BitVec 8)) (hs : 1224 ≤ sig.length) (hm : msg.length = 24) :
    pkBlocks pk layer tree kp sig msg =
      (List.range 51).flatMap (runBlock pk layer tree kp sig msg) := by
  unfold pkBlocks chainOut
  apply flatMap_range_congr
  intro c hc
  have hd : c < (digits msg).length := by rw [digits,Harness.Shake.Xpk24.wdig_length msg hm]; exact hc
  rw [sigBlocks,at_block _ _ (block_len layer tree kp sig hs) _ hc,
    digit _ _ hd (Harness.Shake.Xpk24.wdig_lt msg c hd), fifteensL,getD_rep _ _ (by omega)]
  rfl

theorem pkBlocks_length (pk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (sig msg : List (BitVec 8)) (hs : 1224 ≤ sig.length) (hm : msg.length = 24) :
    (pkBlocks pk layer tree kp sig msg).length = 3264 := by
  rw [run_eq _ _ _ _ _ _ hs hm]
  exact total _ _ (run_len _ _ _ _ _ _ hs)

theorem node_eq (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 24) (hl : p.lgw = 4)
    (pk sig msg : List (BitVec 8)) (hpk : pk.length = 24) (hs : 1224 ≤ sig.length) (hm : msg.length = 24)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat) :
    node pk layer tree kp sig msg =
      Spec.wotsPkFromSig p (sig.take 1224) msg pk
        { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := kp.toNat } := by
  have hw : p.w - 1 = 15 := by simp only [Spec.Params.w, hl]
  rw [node, valsMsg, run_eq _ _ _ _ _ _ hs hm, Spec.wotsPkFromSig]
  simp only [len51 p hn hl,hw,Harness.Shake.WDig24.wotsDigits_eq p hn hl msg hm]
  rw [T_eq p hf hn _ _ _ hpk]
  have hC : toSpec layer tree 1#32 kp 0#32 0#32 =
      Spec.wotsPkAdrs { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := kp.toNat } := by
    simp [toSpec, Spec.wotsPkAdrs, Spec.Adrs.setTypeAndClear, Spec.WOTS_PK, hla, htr]
  rw [adc,hC]
  refine congrArg (fun y => (SF.sha512From (seedSt512 pk) 128
    ((Spec.wotsPkAdrs { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := kp.toNat }).compress ++ y)).take 24) ?_
  apply flatMap_range_congr
  intro c hc
  rw [at_block _ _ (run_len _ _ _ _ _ _ hs) _ hc,runBlock,sigBlock,adc,
    (chain_val _ _ _ (chunk_length sig hs c hc) _ _).2,
    Spec.chain,Harness.Shake.Xpk24.block_wsig p hn sig c hc]
  have hc' := ofNat_toNat32 c (by omega)
  symm
  refine foldl_inv (fun y => y.length = 24) _ _ (fun y j hy => ?_)
    (fun y j _ => trunc24_length _ (Kg24.compress_length _ _)) _ _ (chunk_length sig hs c hc)
  rw [F_eq p hf hn _ _ _ hpk hy]
  simp only [toSpec, Spec.Adrs.setTypeAndClear,Spec.WOTS_HASH, hla,htr,hc',digits]
  rfl

end Harness.Sha2.Xpk24
