import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32TagMath
import Harness.Sha2.FBatch32Pick
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

/- The input nodes and the parent nodes share the array. The active part
shrinks by a factor of two; the data beyond it remains owned by the frame. -/
def Tier (sp : BitVec 64) (d : Info) (h a m : Nat) : SepProp :=
  ((sp + 9472#64) ↦ₛ rows (node d h) a m) ∗
    memRegion (sp + BitVec.ofNat 64 (9472+32*m)) (32*(128-m))

theorem levelZero (sp : BitVec 64) (d : Info) (a m : Nat) :
    Tier sp d 0 a m =
      ((sp + 9472#64) ↦ₛ rows (leaf d) a m) ∗ memRegion (sp + BitVec.ofNat 64 (9472+32*m)) (32*(128-m)) := by
  have e : node d 0 = leaf d := by funext x;rw [node]
  rw [Tier,e]

def ReadAt (sp : BitVec 64) (d : Info) (h a j l : Nat) : SepProp :=
  ((sp + BitVec.ofNat 64 (9472+64*j)) ↦ₛ rows (node d h) (2*(a+j)) (2*l))

def KeptAt (sp : BitVec 64) (d : Info) (h a j : Nat) : SepProp :=
  ((sp + 9472#64) ↦ₛ rows (node d h) (2*a) (2*j))

theorem pairStep (sp : BitVec 64) (d : Info) (h a j l : Nat) :
    ReadAt sp d h a j (l+1) =
      ((sp + BitVec.ofNat 64 (9472+64*j)) ↦ₛ node d h (2*(a+j))) ∗
       ((sp + BitVec.ofNat 64 (9472+64*j+32)) ↦ₛ node d h (2*(a+j)+1)) ∗ ReadAt sp d h a (j+1) l := by
  rw [ReadAt,ReadAt,Nat.mul_succ,rows_cons,rows_cons,pointsToBytes_append,pointsToBytes_append,
    node_len,node_len,BitVec.add_assoc sp,← BitVec.ofNat_add,
    BitVec.add_assoc sp,← BitVec.ofNat_add]
  rw [show 2*(a+j)+1+1 = 2*(a+(j+1)) by omega,
    show 9472+64*j+32+32 = 9472+64*(j+1) by omega]

theorem keptStep (sp : BitVec 64) (d : Info) (h a j : Nat) :
    KeptAt sp d h a (j+1) =
      KeptAt sp d h a j ∗ ((sp + BitVec.ofNat 64 (9472+64*j)) ↦ₛ node d h (2*(a+j))) ∗
       ((sp + BitVec.ofNat 64 (9472+64*j+32)) ↦ₛ node d h (2*(a+j)+1)) := by
  rw [KeptAt,KeptAt,Nat.mul_succ,rows_inc,rows_inc,pointsToBytes_append,pointsToBytes_append,
    List.length_append,lengthRows _ _ (node_len d h),node_len,
    BitVec.add_assoc sp,← BitVec.ofNat_add,BitVec.add_assoc sp,← BitVec.ofNat_add]
  rw [show 2*a+2*j = 2*(a+j) by omega,
    show 2*a+(2*j+1) = 2*(a+j)+1 by omega,
    show 9472+32*(2*j) = 9472+64*j by omega,
    show 9472+(32*(2*j)+32) = 9472+64*j+32 by omega,sepConj_assoc]

theorem emptyRead (sp : BitVec 64) (d : Info) (h a j : Nat) : ReadAt sp d h a j 0 = emp := by
  rw [ReadAt,show rows (node d h) (2*(a+j)) (2*0) = [] from rfl,pointsToBytes_nil]

theorem emptyKept (sp : BitVec 64) (d : Info) (h a : Nat) : KeptAt sp d h a 0 = emp := by
  rw [KeptAt,show rows (node d h) (2*a) (2*0) = [] from rfl,pointsToBytes_nil]

theorem startRead (sp : BitVec 64) (d : Info) (h a m : Nat) :
    Tier sp d h (2*a) (2*m) = ReadAt sp d h a 0 m ∗
      memRegion (sp + BitVec.ofNat 64 (9472+32*(2*m))) (32*(128-(2*m))) := by
  simp only [ReadAt,Tier,Nat.add_zero,Nat.mul_zero]

theorem rootTier (sp : BitVec 64) (d : Info) (h i : Nat) :
    Tier sp d h i 1 = ((sp + 9472#64) ↦ₛ node d h i) ∗
      memRegion (sp + 9504#64) 4064 := by
  rw [Tier,rows_cons,show rows (node d h) (i+1) 0 = [] from rfl,List.append_nil]

end Harness.Sha2.FBatch32
