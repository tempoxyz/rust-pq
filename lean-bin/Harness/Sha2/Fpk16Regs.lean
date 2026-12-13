import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Math
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.ThashVals16
arm64_proof_prelude

def Regs (s : State) (d : Args) (i : Nat) : Prop :=
  s.readReg64 (.gpr 20#5) = BitVec.setWidth 64 (be32 d.kp) ∧
  s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 i ∧
  s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (64*i) ∧
  s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (d.start 16 i) ∧
  s.readReg64 (.gpr 25#5) = 128#64 ∧
  s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a ∧
  s.readReg64 (.gpr 27#5) = 3#64 ∧
  s.readReg64 (.gpr 28#5) = 48#64 ∧
  s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (64*d.k)

def Index (s : State) (d : Args) (i : Nat) : Prop :=
  s.readReg64 (.gpr 20#5) = BitVec.setWidth 64 (be32 d.kp) ∧
  s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 i ∧
  s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (64*i) ∧
  s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (d.start 16 i) ∧
  s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (d.index i) ∧
  s.readReg64 (.gpr 25#5) = 128#64 ∧
  s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a ∧
  s.readReg64 (.gpr 27#5) = 3#64 ∧
  s.readReg64 (.gpr 28#5) = 48#64 ∧
  s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (64*d.k)

def Target (s : State) (d : Args) (i : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = (s.sp + 544#64 + BitVec.ofNat 64 (64*i)) ∧
  s.readReg64 (.gpr 20#5) = BitVec.setWidth 64 (be32 d.kp) ∧
  s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 i ∧
  s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (64*i) ∧
  s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (d.start 16 i) ∧
  s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (d.index i) ∧
  s.readReg64 (.gpr 25#5) = 128#64 ∧
  s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a ∧
  s.readReg64 (.gpr 27#5) = 3#64 ∧
  s.readReg64 (.gpr 28#5) = 48#64 ∧
  s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (64*d.k)

def Shifts (p : BitVec 64) (d : Args) : SepProp :=
  ((p + 480#64) ↦₃₂ d.layer) ∗
       ((p + 464#64) ↦₃₂ d.typ) ∗
       ((p + 448#64) ↦₆₄ rev64 d.tree) ∗
       ((p + 432#64) ↦₆₄ (rev64 d.tree >>> 8)) ∗
       ((p + 424#64) ↦₆₄ (rev64 d.tree >>> 16)) ∗
       ((p + 416#64) ↦₆₄ (rev64 d.tree >>> 24)) ∗
       ((p + 400#64) ↦₆₄ (rev64 d.tree >>> 32)) ∗
       ((p + 384#64) ↦₆₄ (rev64 d.tree >>> 40)) ∗
       ((p + 368#64) ↦₆₄ (rev64 d.tree >>> 48)) ∗
       ((p + 360#64) ↦₆₄ (rev64 d.tree >>> 56)) ∗
       ((p + 352#64) ↦₃₂ (be32 d.kp >>> 8)) ∗
       ((p + 344#64) ↦₃₂ (be32 d.kp >>> 16)) ∗
       ((p + 336#64) ↦₃₂ (be32 d.kp >>> 24)) ∗
       ((p + 320#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((p + 328#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((p + 536#64) ↦₆₄ d.sigp)

def Stride (p : BitVec 64) (d : Args) : SepProp :=
  ((p + 496#64) ↦₆₄ BitVec.ofNat 64 (16*(d.a+1)))

def IndexMem (p : BitVec 64) (d : Args) (dp : BitVec 64) : SepProp :=
  ((p + 512#64) ↦₆₄ dp) ∗
       ((p + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
  (dp ↦ₛ Shake.Fpk24.enc d.digits)

theorem saveTarget (s t : State) (d : Args) (i : Nat) (h : Target s d i)
    (hs : t.sp = s.sp) (hc : CalleeSavedPreserved s t) : Target t d i := by
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, _⟩ := hc
  simp only [Target,hs,x19,x20,x21,x22,x23,x24,x25,x26,x27,x28,x29] at h ⊢
  exact h

theorem addrBytes (d : Args) (i : Nat) :
    (d.address i).compress =
      [d.layer.extractLsb' 0 8, d.tree.extractLsb' 56 8, d.tree.extractLsb' 48 8, d.tree.extractLsb' 40 8, d.tree.extractLsb' 32 8, d.tree.extractLsb' 24 8, d.tree.extractLsb' 16 8, d.tree.extractLsb' 8 8, d.tree.extractLsb' 0 8, d.typ.extractLsb' 0 8, d.kp.extractLsb' 24 8, d.kp.extractLsb' 16 8, d.kp.extractLsb' 8 8, d.kp.extractLsb' 0 8, 0#8, 0#8, 0#8, 0#8, (BitVec.ofNat 32 (d.index i)).extractLsb' 24 8, (BitVec.ofNat 32 (d.index i)).extractLsb' 16 8, (BitVec.ofNat 32 (d.index i)).extractLsb' 8 8, (BitVec.ofNat 32 (d.index i)).extractLsb' 0 8] := by
  exact ThashVals16.adc_eq d.layer d.tree d.typ d.kp 0#32 (BitVec.ofNat 32 (d.index i))

end Harness.Sha2.Fpk16
