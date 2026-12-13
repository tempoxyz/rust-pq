import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch24Guard
import Harness.Sha2.Fpk24View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg24 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk24 (Parts parts_of thirdWord middleWord lastWord hiHeight)

def R2 (s : State) (d : Info) (p : BitVec 64) (j h : Nat) (l r : Parts) : Prop :=
  s.readReg64 (.gpr 29#5) = 0x200808#64 ∧
      s.readReg64 (.gpr 25#5) = (s.sp + 12512#64) ∧
      s.readReg64 (.gpr 23#5) = (s.sp + 13152#64) ∧
      s.readReg64 (.gpr 27#5) = (iv d).1 ∧
      s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j ∧
      s.readReg64 (.gpr 8#5) = 0#64 ∧
      s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 r.hi ∧
      s.readReg64 (.gpr 22#5) = middleWord l r ∧
      s.readReg64 (.gpr 28#5) = p+26#64 ∧
      s.readReg64 (.gpr 9#5) = BitVec.setWidth 64 (r.m0.extractLsb' 0 8) ∧
      s.readReg64 (.gpr 10#5) = p+26#64

def R3 (s : State) (d : Info) (p : BitVec 64) (j : Nat) (r : Parts) : Prop :=
  s.readReg64 (.gpr 29#5) = 0x200808#64 ∧
      s.readReg64 (.gpr 25#5) = (s.sp + 12512#64) ∧
      s.readReg64 (.gpr 23#5) = (s.sp + 13152#64) ∧
      s.readReg64 (.gpr 27#5) = (iv d).1 ∧
      s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j ∧
      s.readReg64 (.gpr 8#5) = 0#64 ∧
      s.readReg64 (.gpr 10#5) = p+26#64 ∧
      s.readReg64 (.gpr 28#5) = p+26#64 ∧
      s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 r.hi

def R4 (s : State) (d : Info) (j : Nat) (r : Parts) : Prop :=
  s.readReg64 (.gpr 29#5) = 0x200808#64 ∧
      s.readReg64 (.gpr 25#5) = (s.sp + 12512#64) ∧
      s.readReg64 (.gpr 23#5) = (s.sp + 13152#64) ∧
      s.readReg64 (.gpr 27#5) = (iv d).1 ∧
      s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j ∧
      s.readReg64 (.gpr 8#5) = 0#64 ∧
      s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 r.hi


end Reduce

end Harness.Sha2.FBatch24
