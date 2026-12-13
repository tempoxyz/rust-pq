import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk24Wide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg24
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.ThashVals16

def iv (d : Info) : Spec.SHA512.State :=
  ((seedSt512 d.pk)[0]!,
   (seedSt512 d.pk)[1]!,
   (seedSt512 d.pk)[2]!,
   (seedSt512 d.pk)[3]!,
   (seedSt512 d.pk)[4]!,
   (seedSt512 d.pk)[5]!,
   (seedSt512 d.pk)[6]!,
   (seedSt512 d.pk)[7]!)

theorem seed_iv (d : Info) : seedSt512 d.pk = [(iv d).1, (iv d).2.1, (iv d).2.2.1, (iv d).2.2.2.1, (iv d).2.2.2.2.1, (iv d).2.2.2.2.2.1, (iv d).2.2.2.2.2.2.1, (iv d).2.2.2.2.2.2.2] := by
  unfold iv
  have h := seedSt512_length d.pk
  generalize seedSt512 d.pk = L at *
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ : ∃ w0 w1 w2 w3 w4 w5 w6 w7, L = [w0, w1, w2, w3, w4, w5, w6, w7] :=
    match L, h with
    | [w0, w1, w2, w3, w4, w5, w6, w7], _ => ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩
  rfl

def Spilled (sp : BitVec 64) (d : Info) : SepProp :=
  ((sp + 120#64) ↦₆₄ (iv d).2.1) ∗
       ((sp + 96#64) ↦₆₄ (iv d).2.2.1) ∗
       ((sp + 88#64) ↦₆₄ (iv d).2.2.2.1) ∗
       ((sp + 80#64) ↦₆₄ (iv d).2.2.2.2.1) ∗
       ((sp + 72#64) ↦₆₄ (iv d).2.2.2.2.2.1) ∗
       ((sp + 64#64) ↦₆₄ (iv d).2.2.2.2.2.2.1) ∗
       ((sp + 56#64) ↦₆₄ (iv d).2.2.2.2.2.2.2)

def Fixed (s : State) (d : Info) : Prop :=
  s.readReg64 (.gpr 29#5) = 0x200808#64 ∧
      s.readReg64 (.gpr 25#5) = (s.sp + 12512#64) ∧
      s.readReg64 (.gpr 23#5) = (s.sp + 13152#64) ∧
      s.readReg64 (.gpr 27#5) = (iv d).1

def Work (s : State) (d : Info) (j : Nat) : Prop :=
  s.readReg64 (.gpr 29#5) = 0x200808#64 ∧
      s.readReg64 (.gpr 25#5) = (s.sp + 12512#64) ∧
      s.readReg64 (.gpr 23#5) = (s.sp + 13152#64) ∧
      s.readReg64 (.gpr 27#5) = (iv d).1 ∧
      s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j

def Finish (s : State) (d : Info) (m j : Nat) : Prop :=
  s.readReg64 (.gpr 29#5) = 0x200808#64 ∧
      s.readReg64 (.gpr 25#5) = (s.sp + 12512#64) ∧
      s.readReg64 (.gpr 23#5) = (s.sp + 13152#64) ∧
      s.readReg64 (.gpr 27#5) = (iv d).1 ∧
      s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j ∧
      s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 m ∧
      s.readReg64 (.gpr 2#5) = (iv d).2.1 ∧
      s.readReg64 (.gpr 3#5) = (iv d).2.2.1

def Step (s : State) (d : Info) (m j : Nat) : Prop :=
  s.readReg64 (.gpr 29#5) = 0x200808#64 ∧
      s.readReg64 (.gpr 25#5) = (s.sp + 12512#64) ∧
      s.readReg64 (.gpr 23#5) = (s.sp + 13152#64) ∧
      s.readReg64 (.gpr 27#5) = (iv d).1 ∧
      s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j ∧
      s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 m ∧
      s.readReg64 (.gpr 15#5) = (s.sp + 9440#64)

def feed (d : Info) (v : Spec.SHA512.State) := (Xpk24.asBytes (rev64 (v.1 + (iv d).1)) (rev64 (v.2.1 + (iv d).2.1)) (rev64 (v.2.2.1 + (iv d).2.2.1)))

theorem feed_eq (d : Info) (blk : List (BitVec 8)) :
    feed d (rounds (Spec.SHA512.schedule blk) (iv d) 80) =
      truncH (Spec.SHA512.compress (seedSt512 d.pk) blk) := by
  rw [feed,seed_iv d,C512.compress_eq,Xpk24.digest]

end Reduce

end Harness.Sha2.FBatch24
