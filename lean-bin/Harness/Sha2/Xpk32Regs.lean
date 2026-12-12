import Harness.Sha2.Xpk32Code
import Harness.Sha2.Xpk32Math
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.ThashVals16
arm64_proof_prelude

def Regs (s : State) (sigp : BitVec 64) (len : Nat) (_tree : BitVec 64) (_kp : BitVec 32) (k : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = (s.sp + 336#64) ∧
     s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (64 * k) ∧
     s.readReg64 (.gpr 22#5) = 3#64 ∧
     s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (k) ∧
     s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (len / 32) ∧
     s.readReg64 (.gpr 25#5) = (BitVec.ofNat 64 (64 * k) - 4288#64) ∧
     s.readReg64 (.gpr 26#5) = (sigp + BitVec.ofNat 64 (32 * k)) ∧
     s.readReg64 (.gpr 27#5) = 0x10f7#64 ∧
     s.readReg64 (.gpr 28#5) = 176#64

def CopyRegs (s : State) (sigp : BitVec 64) (len : Nat) (_tree : BitVec 64) (_kp : BitVec 32) (k : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = (s.sp + 336#64) ∧
     s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (64 * k) ∧
     s.readReg64 (.gpr 21#5) = ((s.sp + 336#64 + BitVec.ofNat 64 (64 * k)) - 4288#64) ∧
     s.readReg64 (.gpr 22#5) = 3#64 ∧
     s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (k) ∧
     s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (len / 32) ∧
     s.readReg64 (.gpr 25#5) = (BitVec.ofNat 64 (64 * k) - 4288#64) ∧
     s.readReg64 (.gpr 26#5) = (sigp + BitVec.ofNat 64 (32 * k)) ∧
     s.readReg64 (.gpr 27#5) = 0x10f7#64 ∧
     s.readReg64 (.gpr 28#5) = 176#64 ∧
     s.readReg64 (.gpr 29#5) = (s.sp + 336#64 + BitVec.ofNat 64 (64 * k))

def Slots (p : BitVec 64) (_len : Nat) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) : SepProp :=
  ((p + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((p + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((p + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((p + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((p + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((p + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((p + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((p + 264#64) ↦₆₄ rev64 tree) ∗
       ((p + 144#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 8 16))) ∗
       ((p + 152#64) ↦₆₄ 0#64) ∗
       ((p + 160#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 16 16))) ∗
       ((p + 168#64) ↦₆₄ 0#64) ∗
       ((p + 176#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 24 16))) ∗
       ((p + 184#64) ↦₆₄ 0#64) ∗
       ((p + 192#64) ↦₆₄ (((be32 kp).extractLsb' 24 16) ++ ((be32 kp).extractLsb' 16 16) ++ ((be32 kp).extractLsb' 8 16) ++ ((be32 kp).extractLsb' 0 16))) ∗
       ((p + 200#64) ↦₆₄ 0#64) ∗
       ((p + 276#64) ↦₃₂ layer)

theorem adc_k (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (k : Nat) (hk : k < 67) :
    adc layer tree 0#32 kp (BitVec.ofNat 32 k) 0#32 =
      [layer.extractLsb' 0 8,tree.extractLsb' 56 8, tree.extractLsb' 48 8, tree.extractLsb' 40 8, tree.extractLsb' 32 8, tree.extractLsb' 24 8, tree.extractLsb' 16 8, tree.extractLsb' 8 8, tree.extractLsb' 0 8,0#8,
       kp.extractLsb' 24 8, kp.extractLsb' 16 8, kp.extractLsb' 8 8, kp.extractLsb' 0 8,0#8,0#8,0#8,BitVec.ofNat 8 k,0#8,0#8,0#8,0#8] := by
  have h : adc layer tree 0#32 kp (BitVec.ofNat 32 k) 0#32 = _ := ThashVals16.adc_eq layer tree 0#32 kp (BitVec.ofNat 32 k) 0#32
  rw [h]
  simp only [BitVec.reduceExtractLsb',List.cons.injEq,true_and,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow] <;> omega

theorem copy_more {s t : State} {sigp : BitVec 64} {len k : Nat} {tree : BitVec 64} {kp : BitVec 32}
    (r : CopyRegs s sigp len tree kp k) (h : CalleeSavedPreserved s t) (sp : t.sp = s.sp) :
    CopyRegs t sigp len tree kp k := by
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩ := r
  obtain ⟨a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,_⟩ := h
  unfold CopyRegs
  rw [sp]
  exact ⟨a19.trans x19, a20.trans x20, a21.trans x21, a22.trans x22, a23.trans x23, a24.trans x24, a25.trans x25, a26.trans x26, a27.trans x27, a28.trans x28, a29.trans x29⟩

end Harness.Sha2.Xpk32
