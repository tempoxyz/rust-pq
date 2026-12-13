import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32Guard
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

def R2 (s : State) (d : Info) (p : BitVec 64) (j h : Nat) (l r : Parts) : Prop :=
  s.readReg64 (.gpr 29#5) = 0x200808#64 ∧
      s.readReg64 (.gpr 20#5) = (s.sp + 13568#64) ∧
      s.readReg64 (.gpr 24#5) = (s.sp + 14208#64) ∧
      s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 j ∧
      s.readReg64 (.gpr 8#5) = 0#64 ∧
      s.readReg64 (.gpr 19#5) = p ∧
      s.readReg64 (.gpr 26#5) = l.m2 ∧
      s.readReg64 (.gpr 27#5) = middleWord l r ∧
      s.readReg64 (.gpr 9#5) = p

def R3 (s : State) (d : Info) (p : BitVec 64) (j : Nat) (r : Parts) : Prop :=
  s.readReg64 (.gpr 29#5) = 0x200808#64 ∧
      s.readReg64 (.gpr 20#5) = (s.sp + 13568#64) ∧
      s.readReg64 (.gpr 24#5) = (s.sp + 14208#64) ∧
      s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 j ∧
      s.readReg64 (.gpr 8#5) = 0#64 ∧
      s.readReg64 (.gpr 10#5) = p+34#64 ∧
      s.readReg64 (.gpr 9#5) = p+34#64

def R4 (s : State) (d : Info) (j : Nat) (r : Parts) : Prop :=
  s.readReg64 (.gpr 29#5) = 0x200808#64 ∧
      s.readReg64 (.gpr 20#5) = (s.sp + 13568#64) ∧
      s.readReg64 (.gpr 24#5) = (s.sp + 14208#64) ∧
      s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 j ∧
      s.readReg64 (.gpr 8#5) = 0#64


end Reduce

end Harness.Sha2.FBatch32
