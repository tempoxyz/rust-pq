import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32Core
import Harness.Sha2.FBatch32Tier
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

def firstWord (d : Info) : BitVec 64 :=
  0#8 ++ d.tree.extractLsb' 8 56

def prefixWord (d : Info) : BitVec 64 :=
  rev64 (d.tree.extractLsb' 0 8 ++ 3#8 ++ d.kp ++ 0#16)

def secondWord (d : Info) (h : BitVec 32) : BitVec 64 :=
  rev64 (prefixWord d ||| (be32 h).setWidth 64 <<< 48)

def payloadBlock (d : Info) (j ti : Nat) (l r : Parts) :=
  pairBlk (adc 0#32 d.tree 3#32 d.kp (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 ti)) l.bytes r.bytes

def baseWords (d : Info) (h p : BitVec 32) (l r : Parts) :=
  [firstWord d,
   secondWord d h,
   thirdWord h p l,
   rev64 l.m0,
   rev64 l.m1,
   rev64 l.m2,
   rev64 (middleWord l r),
   rev64 r.m0,
   rev64 r.m1,
   rev64 r.m2,
   lastWord r,
   0#64,
   0#64,
   0#64,
   0#64,
   1712#64]

private theorem code_bytes (d : Info) (h p : BitVec 32) :
    adc 0#32 d.tree 3#32 d.kp h p = [0#8, d.tree.extractLsb' 56 8, d.tree.extractLsb' 48 8, d.tree.extractLsb' 40 8, d.tree.extractLsb' 32 8, d.tree.extractLsb' 24 8, d.tree.extractLsb' 16 8, d.tree.extractLsb' 8 8, d.tree.extractLsb' 0 8, 3#8, d.kp.extractLsb' 24 8, d.kp.extractLsb' 16 8, d.kp.extractLsb' 8 8, d.kp.extractLsb' 0 8, h.extractLsb' 24 8, h.extractLsb' 16 8, h.extractLsb' 8 8, h.extractLsb' 0 8, p.extractLsb' 24 8, p.extractLsb' 16 8, p.extractLsb' 8 8, p.extractLsb' 0 8] :=
  ThashVals16.adc_eq ..

set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem words_eq (d : Info) (j ti : Nat) (l r : Parts) :
    Spec.SHA512.blockWords (payloadBlock d j ti l r) =
      baseWords d (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 ti) l r := by
  simp only [payloadBlock,pairBlk,code_bytes,Parts.bytes,List.replicate_succ,List.replicate_zero,
    List.cons_append,List.nil_append]
  rw [C512.blockWords_lit]
  simp only [baseWords,List.cons.injEq,and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold firstWord;bv_slice
  · unfold secondWord prefixWord be32 rev64;bv_slice
  · unfold thirdWord hiHeight be32 rev64;bv_slice
  · unfold rev64;bv_slice
  · unfold rev64;bv_slice
  · unfold rev64;bv_slice
  · unfold middleWord rev64;bv_slice
  · unfold rev64;bv_slice
  · unfold rev64;bv_slice
  · unfold rev64;bv_slice
  · unfold lastWord rev64;bv_slice
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem sameNode (d : Info) (h ti : Nat) (l r : Parts)
    (hl : l.bytes = node d h (2*ti)) (hr : r.bytes = node d h (2*ti+1)) :
    truncH (Spec.SHA512.compress (seedSt512 d.pk) (payloadBlock d h ti l r)) =
      node d (h+1) ti := by
  rw [payloadBlock,hl,hr,node]
  rfl

end Reduce

end Harness.Sha2.FBatch32
