import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch24Math
import Harness.Sha2.ThashVals16Base
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

theorem rows_cons (f : Nat → List (BitVec 8)) (a l : Nat) :
    rows f a (l+1) = f a ++ rows f (a+1) l := by
  induction l with
  | zero => rw [rows_inc,Nat.add_zero];simp [rows]
  | succ l ih =>
    rw [rows_inc f a _,ih,rows_inc f (a+1),List.append_assoc,show a+(l+1) = a+1+l by omega]

def front (d : Info) : List (BitVec 8) :=
  [0#8,d.tree.extractLsb' 56 8,d.tree.extractLsb' 48 8,d.tree.extractLsb' 40 8,d.tree.extractLsb' 32 8,d.tree.extractLsb' 24 8,d.tree.extractLsb' 16 8,d.tree.extractLsb' 8 8,d.tree.extractLsb' 0 8]

def behind (d : Info) (i : Nat) : List (BitVec 8) :=
  [d.kp.extractLsb' 24 8,d.kp.extractLsb' 16 8,d.kp.extractLsb' 8 8,d.kp.extractLsb' 0 8,
   0#8,0#8,0#8,0#8,(BitVec.ofNat 32 i).extractLsb' 24 8,(BitVec.ofNat 32 i).extractLsb' 16 8,(BitVec.ofNat 32 i).extractLsb' 8 8,(BitVec.ofNat 32 i).extractLsb' 0 8] ++
   secret d i ++ [128#8] ++ List.replicate 15 0#8 ++ [3#8,112#8]

def unchanged (p : BitVec 64) (d : Info) (i : Nat) : SepProp :=
  (p ↦ₛ front d) ∗ ((p + 10#64) ↦ₛ behind d i)

theorem typed (d : Info) (i : Nat) (b : BitVec 32) (p : BitVec 64) :
    (p ↦ₛ stage d b i) = ((p + 9#64) ↦₈ b.extractLsb' 0 8) ∗ unchanged p d i := by
  have e : stage d b i = front d ++ b.extractLsb' 0 8 :: behind d i := by
    rw [stage,shortBlk,
      show (d.addr b 0 i).compress = _ from
        ThashVals16.adc_eq 0#32 d.tree b d.kp 0#32 (BitVec.ofNat 32 i)]
    rfl
  rw [e,pointsToBytes_append,show (front d).length = 9 from rfl,pointsToBytes_cons,unchanged,
    BitVec.add_assoc,sepConj_left_comm]
  rfl

/-- Each iteration changes only the address domain, not the PRF result. -/
theorem typedPair (d : Info) (i k : Nat) (b : BitVec 32) (p : BitVec 64) :
    (p ↦ₛ rows (stage d b) i (2*k+2)) =
      ((p + 9#64) ↦₈ b.extractLsb' 0 8) ∗ ((p + 73#64) ↦₈ b.extractLsb' 0 8) ∗
      unchanged p d i ∗ unchanged (p+64#64) d (i+1) ∗
      ((p+128#64) ↦ₛ rows (stage d b) (i+2) (2*k)) := by
  rw [rows_cons, rows_cons,pointsToBytes_append,stage_len,pointsToBytes_append,stage_len,
    typed,typed,BitVec.add_assoc p,BitVec.add_assoc p]
  simp only [BitVec.reduceAdd];ac_rfl

end Harness.Sha2.FBatch24
