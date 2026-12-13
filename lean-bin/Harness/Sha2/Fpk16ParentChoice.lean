import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentCopy
import Harness.Sha2.Fpk16ParentMath
import Harness.Sha2.Fpk16Pick
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


namespace Path

def pcOf : Nat → BitVec 64
  | 1 => 0x217008#64
  | 2 => 0x217028#64
  | 3 => 0x217040#64
  | 4 => 0x217058#64
  | 5 => 0x217070#64
  | 6 => 0x217088#64
  | 7 => 0x2170a0#64
  | 8 => 0x2170b8#64
  | 9 => 0x2170d0#64
  | 10 => 0x2170e8#64
  | 11 => 0x217100#64
  | 12 => 0x217118#64
  | 13 => 0x217130#64
  | 14 => 0x217148#64
  | 15 => 0x217160#64
  | 16 => 0x217178#64
  | 17 => 0x217190#64
  | 18 => 0x2171a8#64
  | 19 => 0x2171c4#64
  | 20 => 0x2171e0#64
  | 21 => 0x2171fc#64
  | 22 => 0x217218#64
  | 23 => 0x217234#64
  | 24 => 0x217250#64
  | 25 => 0x21726c#64
  | 26 => 0x217288#64
  | 27 => 0x2172a4#64
  | 28 => 0x2172c0#64
  | 29 => 0x2172dc#64
  | 30 => 0x2172f8#64
  | 31 => 0x217314#64
  | 32 => 0x217330#64
  | 33 => 0x21734c#64
  | 34 => 0x217374#64
  | 35 => 0x217398#64
  | _ => 0#64

def stop (k : Nat) := if k ≤ 17 ∨ k = 35 then 0x216d78#64 else 0x217368#64

theorem stepCopy (i : Nat) (hi : 0 < i) (hm : i < 35) :
    Copy i (pcOf i) (pcOf (i+1)) (stop (i+1)) (slotOf i) := by
  cases i
  · omega
  rename_i i
  cases i
  · exact copy1
  rename_i i
  cases i
  · exact copy2
  rename_i i
  cases i
  · exact copy3
  rename_i i
  cases i
  · exact copy4
  rename_i i
  cases i
  · exact copy5
  rename_i i
  cases i
  · exact copy6
  rename_i i
  cases i
  · exact copy7
  rename_i i
  cases i
  · exact copy8
  rename_i i
  cases i
  · exact copy9
  rename_i i
  cases i
  · exact copy10
  rename_i i
  cases i
  · exact copy11
  rename_i i
  cases i
  · exact copy12
  rename_i i
  cases i
  · exact copy13
  rename_i i
  cases i
  · exact copy14
  rename_i i
  cases i
  · exact copy15
  rename_i i
  cases i
  · exact copy16
  rename_i i
  cases i
  · exact copy17
  rename_i i
  cases i
  · exact copy18
  rename_i i
  cases i
  · exact copy19
  rename_i i
  cases i
  · exact copy20
  rename_i i
  cases i
  · exact copy21
  rename_i i
  cases i
  · exact copy22
  rename_i i
  cases i
  · exact copy23
  rename_i i
  cases i
  · exact copy24
  rename_i i
  cases i
  · exact copy25
  rename_i i
  cases i
  · exact copy26
  rename_i i
  cases i
  · exact copy27
  rename_i i
  cases i
  · exact copy28
  rename_i i
  cases i
  · exact copy29
  rename_i i
  cases i
  · exact copy30
  rename_i i
  cases i
  · exact copy31
  rename_i i
  cases i
  · exact copy32
  rename_i i
  cases i
  · exact copy33
  rename_i i
  cases i
  · exact copy34
  rename_i i
  omega



theorem extract (d : Args) (j i : Nat) (g : Good d 16) (hj : j < d.a) (hi : i < d.k) :
    ProofLib.ByteSlice.slice (processed d j) (64*i+22) 16 = atNode d i (j+1) := by
  have h : Spec.SHA256.blockAt (processed d j) i = hashed d j i :=
    Chunks.at_block _ _ (hashLen g hj) i hi
  have ha := adrs_compress_length (addr d j i)
  have hl := atNode_len d i (j+1)
  have hx := congrArg (fun b : List (BitVec 8) => (b.drop 22).take 16) h
  simp only [Spec.SHA256.blockAt,List.drop_take,List.take_take,List.drop_drop,
    Nat.reduceSub,show min 16 42 = 16 from rfl,hashed,pairBlk,List.append_assoc] at hx
  rw [ProofLib.ByteSlice.slice,hx,Kg16.drop_len_append _ _ 22 0 ha,List.drop_zero,← hl,List.take_left]

theorem payload (sp : BitVec 64) (d : Args) (j i : Nat) (g : Good d 16) (hj : j < d.a) (hi : i < d.k) :
    ((sp + 544#64) ↦ₛ processed d j) =
      ((sp + BitVec.ofNat 64 (544+64*i+22)) ↦ₛ atNode d i (j+1)) ∗
       ((sp + 544#64) ↦ₛ (processed d j).take (64*i+22)) ∗
       (((sp + 544#64) + BitVec.ofNat 64 (64*i+22+16)) ↦ₛ (processed d j).drop (64*i+22+16)) := by
  rw [pointsToBytes_focus _ _ (64*i+22) 16 (by rw [procLen g hj];omega),extract d j i g hj hi]
  rw [show (sp + BitVec.ofNat 64 (544+64*i+22)) = (sp + 544#64) + BitVec.ofNat 64 (64*i+22) by
    rw [BitVec.add_assoc,← BitVec.ofNat_add];congr 2]

theorem appendParent (sp : BitVec 64) (d : Args) (j i : Nat) :
    ((sp + 3064#64) ↦ₛ tier d (j+1) (i+1)) = ((sp + 3064#64) ↦ₛ tier d (j+1) i) ∗ ((sp + BitVec.ofNat 64 (3064+16*i)) ↦ₛ atNode d i (j+1)) := by
  have hl := tier_length d (j+1) i
  unfold tier at hl ⊢
  rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,pointsToBytes_append,hl,
    BitVec.add_assoc,← BitVec.ofNat_add]


end Path

end Harness.Sha2.Fpk16
