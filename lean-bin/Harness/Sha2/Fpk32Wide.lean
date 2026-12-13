import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Rounds
import Harness.Sha2.Fpk32Schedule
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk32Wide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.Forest Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

/-- Regardless of the number of trees the same eight chaining words are
spilled once, then loaded in every iteration. -/
def iv (d : Args) : Spec.SHA512.State :=
  ((seedSt512 d.pk)[0]!,
   (seedSt512 d.pk)[1]!,
   (seedSt512 d.pk)[2]!,
   (seedSt512 d.pk)[3]!,
   (seedSt512 d.pk)[4]!,
   (seedSt512 d.pk)[5]!,
   (seedSt512 d.pk)[6]!,
   (seedSt512 d.pk)[7]!)

theorem seed_iv (d : Args) : seedSt512 d.pk = [(iv d).1, (iv d).2.1, (iv d).2.2.1, (iv d).2.2.2.1, (iv d).2.2.2.2.1, (iv d).2.2.2.2.2.1, (iv d).2.2.2.2.2.2.1, (iv d).2.2.2.2.2.2.2] := by
  unfold iv
  have h := seedSt512_length d.pk
  generalize seedSt512 d.pk = L at *
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ : ∃ w0 w1 w2 w3 w4 w5 w6 w7, L = [w0, w1, w2, w3, w4, w5, w6, w7] :=
    match L, h with
    | [w0, w1, w2, w3, w4, w5, w6, w7], _ => ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩
  rfl

def Spilled (sp : BitVec 64) (d : Args) : SepProp :=
  ((sp + 72#64) ↦₆₄ (iv d).2.2.2.2.2.2.2) ∗
       ((sp + 80#64) ↦₆₄ (iv d).2.2.2.2.2.2.1) ∗
       ((sp + 88#64) ↦₆₄ (iv d).2.2.2.2.2.1) ∗
       ((sp + 96#64) ↦₆₄ (iv d).2.2.2.2.1) ∗
       ((sp + 112#64) ↦₆₄ (iv d).2.2.2.1) ∗
       ((sp + 120#64) ↦₆₄ (iv d).2.2.1) ∗
       ((sp + 128#64) ↦₆₄ (iv d).2.1) ∗
       ((sp + 144#64) ↦₆₄ (iv d).1)

def Fixed (s : State)  : Prop :=
  s.readReg64 (.gpr 20#5) = 0x200808#64 ∧
  s.readReg64 (.gpr 22#5) = (s.sp + 3888#64) ∧
  s.readReg64 (.gpr 26#5) = (s.sp + 4528#64)

def Work (s : State) (out : BitVec 64) : Prop :=
  s.readReg64 (.gpr 20#5) = 0x200808#64 ∧
  s.readReg64 (.gpr 22#5) = (s.sp + 3888#64) ∧
  s.readReg64 (.gpr 26#5) = (s.sp + 4528#64) ∧
  s.readReg64 (.gpr 29#5) = out

def Rise (s : State) (d : Args) (i j : Nat) : Prop :=
  s.readReg64 (.gpr 20#5) = 0x200808#64 ∧
  s.readReg64 (.gpr 22#5) = (s.sp + 3888#64) ∧
  s.readReg64 (.gpr 26#5) = (s.sp + 4528#64) ∧
  s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 i ∧
  s.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (j+1) ∧
  s.readReg64 (.gpr 6#5) = (s.sp + 2488#64) ∧
  s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k

def Finish (s : State) (d : Args) (i : Nat) (out : BitVec 64) : Prop :=
  s.readReg64 (.gpr 20#5) = 0x200808#64 ∧
  s.readReg64 (.gpr 22#5) = (s.sp + 3888#64) ∧
  s.readReg64 (.gpr 26#5) = (s.sp + 4528#64) ∧
  s.readReg64 (.gpr 29#5) = out ∧
  s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k ∧
  s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 i ∧
  s.readReg64 (.gpr 2#5) = (iv d).1 ∧
  s.readReg64 (.gpr 3#5) = (iv d).2.1 ∧
  s.readReg64 (.gpr 4#5) = (iv d).2.2.1 ∧
  s.readReg64 (.gpr 5#5) = (iv d).2.2.2.1



def feed (d : Args) (v : Spec.SHA512.State) := (Xpk32.asBytes (rev64 (v.1 + (iv d).1)) (rev64 (v.2.1 + (iv d).2.1)) (rev64 (v.2.2.1 + (iv d).2.2.1)) (rev64 (v.2.2.2.1 + (iv d).2.2.2.1)))

theorem feed_eq (d : Args) (blk : List (BitVec 8)) :
    feed d (rounds (Spec.SHA512.schedule blk) (iv d) 80) =
      truncH (Spec.SHA512.compress (seedSt512 d.pk) blk) := by
  rw [feed,seed_iv d,C512.compress_eq,Xpk32.digest]


end Harness.Sha2.Fpk32
