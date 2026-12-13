import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Wide
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk32Wide
import Harness.Sha2.ThashVals16Base
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.Forest Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

/-- The compiler splits a node 2+24+6 because the 22-byte compressed
    address ends two bytes before a word boundary. -/
structure Parts where
  lo : BitVec 16
  m0 : BitVec 64
  m1 : BitVec 64
  m2 : BitVec 64
  hi : BitVec 48

def Parts.bytes (b : Parts) : List (BitVec 8) := [b.lo.extractLsb' 0 8, b.lo.extractLsb' 8 8, b.m0.extractLsb' 0 8, b.m0.extractLsb' 8 8, b.m0.extractLsb' 16 8, b.m0.extractLsb' 24 8, b.m0.extractLsb' 32 8, b.m0.extractLsb' 40 8, b.m0.extractLsb' 48 8, b.m0.extractLsb' 56 8, b.m1.extractLsb' 0 8, b.m1.extractLsb' 8 8, b.m1.extractLsb' 16 8, b.m1.extractLsb' 24 8, b.m1.extractLsb' 32 8, b.m1.extractLsb' 40 8, b.m1.extractLsb' 48 8, b.m1.extractLsb' 56 8, b.m2.extractLsb' 0 8, b.m2.extractLsb' 8 8, b.m2.extractLsb' 16 8, b.m2.extractLsb' 24 8, b.m2.extractLsb' 32 8, b.m2.extractLsb' 40 8, b.m2.extractLsb' 48 8, b.m2.extractLsb' 56 8, b.hi.extractLsb' 0 8, b.hi.extractLsb' 8 8, b.hi.extractLsb' 16 8, b.hi.extractLsb' 24 8, b.hi.extractLsb' 32 8, b.hi.extractLsb' 40 8]

def firstWord (d : Args) : BitVec 64 :=
  d.layer.extractLsb' 0 8 ++ d.tree.extractLsb' 8 56

def prefixWord (d : Args) : BitVec 64 :=
  rev64 (d.tree.extractLsb' 0 8 ++ d.typ.extractLsb' 0 8 ++ d.kp ++ 0#16)

def secondWord (d : Args) (h : BitVec 32) : BitVec 64 :=
  rev64 (prefixWord d ||| (be32 h).setWidth 64 <<< 48)

def hiHeight (h : BitVec 32) := (be32 h >>> 16).setWidth 64

def thirdWord (h p : BitVec 32) (l : Parts) : BitVec 64 :=
  rev64 (hiHeight h ||| (be32 p).setWidth 64 <<< 16 ||| l.lo.setWidth 64 <<< 48)

def middleWord (l r : Parts) : BitVec 64 :=
  l.hi.setWidth 64 ||| r.lo.setWidth 64 <<< 48

def lastWord (r : Parts) := rev64 (r.hi.setWidth 64 ||| 0x80000000000000#64)

def payloadBlock (d : Args) (j ti : Nat) (l r : Parts) :=
  pairBlk (adc d.layer d.tree d.typ d.kp (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (ti/2))) l.bytes r.bytes

def baseWords (d : Args) (h p : BitVec 32) (l r : Parts) :=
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

private theorem code_bytes (d : Args) (h p : BitVec 32) :
    adc d.layer d.tree d.typ d.kp h p = [d.layer.extractLsb' 0 8, d.tree.extractLsb' 56 8, d.tree.extractLsb' 48 8, d.tree.extractLsb' 40 8, d.tree.extractLsb' 32 8, d.tree.extractLsb' 24 8, d.tree.extractLsb' 16 8, d.tree.extractLsb' 8 8, d.tree.extractLsb' 0 8, d.typ.extractLsb' 0 8, d.kp.extractLsb' 24 8, d.kp.extractLsb' 16 8, d.kp.extractLsb' 8 8, d.kp.extractLsb' 0 8, h.extractLsb' 24 8, h.extractLsb' 16 8, h.extractLsb' 8 8, h.extractLsb' 0 8, p.extractLsb' 24 8, p.extractLsb' 16 8, p.extractLsb' 8 8, p.extractLsb' 0 8] :=
  ThashVals16.adc_eq ..

set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem words_eq (d : Args) (j ti : Nat) (l r : Parts) :
    Spec.SHA512.blockWords (payloadBlock d j ti l r) =
      baseWords d (BitVec.ofNat 32 (j+1)) (BitVec.ofNat 32 (ti/2)) l r := by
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

end Harness.Sha2.Fpk32
