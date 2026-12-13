import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16ParentMath
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

namespace Reduce

def Inner (s : State) (a m j : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = (s.sp + 8432#64) ∧
      s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (a+j) ∧
      s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (64*m) ∧
      s.readReg64 (.gpr 22#5) = 3#64 ∧
      s.readReg64 (.gpr 24#5) = (s.sp + BitVec.ofNat 64 (9456+32*j+16)) ∧
      s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (4*j) ∧
      s.readReg64 (.gpr 26#5) = (s.sp + 8944#64) ∧
      s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a ∧
      s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (64*j) ∧
      s.readReg64 (.gpr 29#5) = 176#64

def Place (s : State) (a m j : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = (s.sp + 8432#64) ∧
      s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (a+j) ∧
      s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (64*m) ∧
      s.readReg64 (.gpr 22#5) = 3#64 ∧
      s.readReg64 (.gpr 23#5) = (s.sp + 240#64 + BitVec.ofNat 64 (64*j)) ∧
      s.readReg64 (.gpr 24#5) = (s.sp + BitVec.ofNat 64 (9456+32*j+16)) ∧
      s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (4*j) ∧
      s.readReg64 (.gpr 26#5) = (s.sp + 8944#64) ∧
      s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a ∧
      s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (64*j) ∧
      s.readReg64 (.gpr 29#5) = 176#64

def Pad (sp : BitVec 64) (d : Info) (h : Nat) : SepProp :=
  ((sp + 136#64) ↦₆₄ rev64 d.tree >>> 8) ∗
       ((sp + 144#64) ↦₆₄ rev64 d.tree >>> 16) ∗
       ((sp + 152#64) ↦₆₄ rev64 d.tree >>> 24) ∗
       ((sp + 160#64) ↦₆₄ rev64 d.tree >>> 32) ∗
       ((sp + 168#64) ↦₆₄ rev64 d.tree >>> 40) ∗
       ((sp + 176#64) ↦₆₄ rev64 d.tree >>> 48) ∗
       ((sp + 184#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       ((sp + 196#64) ↦₃₂ be32 d.kp >>> 8) ∗
       ((sp + 200#64) ↦₃₂ be32 d.kp >>> 16) ∗
       ((sp + 204#64) ↦₃₂ be32 d.kp >>> 24) ∗
       ((sp + 208#64) ↦₆₄ rev64 d.tree) ∗
       ((sp + 216#64) ↦₃₂ be32 d.kp) ∗
       ((sp + 220#64) ↦₃₂ 0#32) ∗
       ((sp + 224#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((sp + 232#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((sp + 64#64) ↦₆₄ BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 8 16))) ∗
       ((sp + 72#64) ↦₆₄ 0#64) ∗
       ((sp + 80#64) ↦₆₄ BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 16 16))) ∗
       ((sp + 88#64) ↦₆₄ 0#64) ∗
       ((sp + 96#64) ↦₆₄ BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 24 16))) ∗
       ((sp + 104#64) ↦₆₄ 0#64) ∗
       ((sp + 112#64) ↦₆₄ (((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 24 16) ++ ((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 16 16) ++ ((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 8 16) ++ ((be32 (BitVec.ofNat 32 (h+1))).extractLsb' 0 16))) ∗
       ((sp + 120#64) ↦₆₄ 0#64)

theorem savedPlace (s t : State) (a m j : Nat) (r : Place s a m j)
    (hs : t.sp = s.sp) (hc : CalleeSavedPreserved s t) : Place t a m j := by
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, _⟩ := hc
  simp only [Place,hs,x19,x20,x21,x22,x23,x24,x25,x26,x27,x28,x29] at r ⊢
  exact r

theorem compressed (d : Info) (h a j : Nat) :
    (d.addr 3#32 (h+1) (a+j)).compress =
      [0#8, d.tree.extractLsb' 56 8, d.tree.extractLsb' 48 8, d.tree.extractLsb' 40 8, d.tree.extractLsb' 32 8, d.tree.extractLsb' 24 8, d.tree.extractLsb' 16 8, d.tree.extractLsb' 8 8, d.tree.extractLsb' 0 8, 3#8, d.kp.extractLsb' 24 8, d.kp.extractLsb' 16 8, d.kp.extractLsb' 8 8, d.kp.extractLsb' 0 8, (BitVec.ofNat 32 (h+1)).extractLsb' 24 8, (BitVec.ofNat 32 (h+1)).extractLsb' 16 8, (BitVec.ofNat 32 (h+1)).extractLsb' 8 8, (BitVec.ofNat 32 (h+1)).extractLsb' 0 8, (BitVec.ofNat 32 (a+j)).extractLsb' 24 8, (BitVec.ofNat 32 (a+j)).extractLsb' 16 8, (BitVec.ofNat 32 (a+j)).extractLsb' 8 8, (BitVec.ofNat 32 (a+j)).extractLsb' 0 8] :=
  ThashVals16.adc_eq 0#32 d.tree 3#32 d.kp (BitVec.ofNat 32 (h+1)) (BitVec.ofNat 32 (a+j))

theorem get0 (x : BitVec 32) : (0#64 ++ (((be32 x).extractLsb' 24 16) ++ ((be32 x).extractLsb' 16 16) ++ ((be32 x).extractLsb' 8 16) ++ ((be32 x).extractLsb' 0 16))).extractLsb' 0 8 = x.extractLsb' 24 8 := by
  unfold be32
  bv_slice

theorem get1 (x : BitVec 32) : (0#64 ++ BitVec.setWidth 64 (((be32 x).extractLsb' 8 16))).extractLsb' 0 8 = x.extractLsb' 16 8 := by
  unfold be32
  bv_slice

theorem get2 (x : BitVec 32) : (0#64 ++ BitVec.setWidth 64 (((be32 x).extractLsb' 16 16))).extractLsb' 0 8 = x.extractLsb' 8 8 := by
  unfold be32
  bv_slice

theorem get3 (x : BitVec 32) : (0#64 ++ BitVec.setWidth 64 (((be32 x).extractLsb' 24 16))).extractLsb' 0 8 = x.extractLsb' 0 8 := by
  unfold be32
  bv_slice


end Reduce

end Harness.Sha2.FBatch16
