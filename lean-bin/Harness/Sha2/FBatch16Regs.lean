import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16Math
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
import Harness.Sha2.SkBlocks24Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16 Harness.Sha2.SkBlocks24
arm64_proof_prelude


def Regs (s : State) (_d : Info) (a _m j : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = 6#64 ∧
      s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a ∧
      s.readReg64 (.gpr 22#5) = (s.sp + 8432#64) ∧
      s.readReg64 (.gpr 23#5) = (s.sp + 8944#64) ∧
      s.readReg64 (.gpr 24#5) = 48#64 ∧
      s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (64*j) ∧
      s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 j ∧
      s.readReg64 (.gpr 28#5) = 128#64 ∧
      s.readReg64 (.gpr 29#5) = 3#64

def Index (s : State) (_d : Info) (a _m j : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = 6#64 ∧
      s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (a+j) ∧
      s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a ∧
      s.readReg64 (.gpr 22#5) = (s.sp + 8432#64) ∧
      s.readReg64 (.gpr 23#5) = (s.sp + 8944#64) ∧
      s.readReg64 (.gpr 24#5) = 48#64 ∧
      s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (64*j) ∧
      s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 j ∧
      s.readReg64 (.gpr 28#5) = 128#64 ∧
      s.readReg64 (.gpr 29#5) = 3#64

def Target (s : State) (_d : Info) (a _m j : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = 6#64 ∧
      s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (a+j) ∧
      s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a ∧
      s.readReg64 (.gpr 22#5) = (s.sp + 8432#64) ∧
      s.readReg64 (.gpr 23#5) = (s.sp + 8944#64) ∧
      s.readReg64 (.gpr 24#5) = 48#64 ∧
      s.readReg64 (.gpr 25#5) = (s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ∧
      s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (64*j) ∧
      s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 j ∧
      s.readReg64 (.gpr 28#5) = 128#64 ∧
      s.readReg64 (.gpr 29#5) = 3#64

def Shifts (p : BitVec 64) (d : Info) : SepProp :=
  ((p + 112#64) ↦₆₄ d.skp) ∗
       ((p + 136#64) ↦₆₄ rev64 d.tree >>> 8) ∗
       ((p + 144#64) ↦₆₄ rev64 d.tree >>> 16) ∗
       ((p + 152#64) ↦₆₄ rev64 d.tree >>> 24) ∗
       ((p + 160#64) ↦₆₄ rev64 d.tree >>> 32) ∗
       ((p + 168#64) ↦₆₄ rev64 d.tree >>> 40) ∗
       ((p + 176#64) ↦₆₄ rev64 d.tree >>> 48) ∗
       ((p + 184#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       ((p + 196#64) ↦₃₂ be32 d.kp >>> 8) ∗
       ((p + 200#64) ↦₃₂ be32 d.kp >>> 16) ∗
       ((p + 204#64) ↦₃₂ be32 d.kp >>> 24) ∗
       ((p + 208#64) ↦₆₄ rev64 d.tree) ∗
       ((p + 216#64) ↦₃₂ be32 d.kp) ∗
       ((p + 220#64) ↦₃₂ 0#32) ∗
       ((p + 224#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((p + 232#64) ↦₆₄ 0xffffffe8fffffff0#64)

def Stride (p : BitVec 64) (m : Nat) : SepProp :=
  ((p + 56#64) ↦₆₄ BitVec.ofNat 64 m)

theorem saveTarget (s t : State) (d : Info) (a m j : Nat) (h : Target s d a m j)
    (hs : t.sp = s.sp) (hc : CalleeSavedPreserved s t) : Target t d a m j := by
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, _⟩ := hc
  simp only [Target,hs,x19,x20,x21,x22,x23,x24,x25,x26,x27,x28,x29] at h ⊢
  exact h

theorem addrBytes (d : Info) (a j : Nat) :
    (d.addr 6#32 0 (a+j)).compress =
      [0#8, d.tree.extractLsb' 56 8, d.tree.extractLsb' 48 8, d.tree.extractLsb' 40 8, d.tree.extractLsb' 32 8, d.tree.extractLsb' 24 8, d.tree.extractLsb' 16 8, d.tree.extractLsb' 8 8, d.tree.extractLsb' 0 8, 6#8, d.kp.extractLsb' 24 8, d.kp.extractLsb' 16 8, d.kp.extractLsb' 8 8, d.kp.extractLsb' 0 8, 0#8, 0#8, 0#8, 0#8, (BitVec.ofNat 32 (a+j)).extractLsb' 24 8, (BitVec.ofNat 32 (a+j)).extractLsb' 16 8, (BitVec.ofNat 32 (a+j)).extractLsb' 8 8, (BitVec.ofNat 32 (a+j)).extractLsb' 0 8] := by
  exact ThashVals16.adc_eq 0#32 d.tree 6#32 d.kp 0#32 (BitVec.ofNat 32 (a+j))

end Harness.Sha2.FBatch16
