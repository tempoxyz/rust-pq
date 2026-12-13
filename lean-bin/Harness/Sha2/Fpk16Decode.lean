import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Mask
import Harness.Sha2.Fpk16Launch
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Frame
import Harness.Shake.Fpk24Body
import Harness.Shake.Xmss16Node
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


open Harness.Shake.Xmss16 (Saved)

set_option maxHeartbeats 24000000 in
theorem decode (s : State) (d : Args) (hmc : MemcpyOk) (off : Nat) (w : BitVec 32)
    (g : Good d 16) (heap : off + 20*d.k+20 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216be8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x5 : s.readReg64 (.gpr 5#5) = d.mdp)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x217404#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.a+1) →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k →
      calleeSavedVRegs t = calleeSavedVRegs s →
      ∀ (dp : BitVec 64) (cap extra top : Nat), Shake.Fpk24.VecOk dp d.k cap off extra top →
      SepWP Harness.Text.textProg target t
      (((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 552#64) ↦₆₄ dp) ∗
       ((s.sp + 560#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (dp + BitVec.ofNat 64 (4*d.k)) (4*cap-4*d.k) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off) extra ∗
       HeapAt top ∗
       (d.mdp ↦ₛ d.md) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 280#64) ↦₃₂ BitVec.ofNat 32 (d.a)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 544#64) ↦₆₄ 0#64) ∗
       ((s.sp + 552#64) ↦₆₄ 4#64) ∗
       ((s.sp + 560#64) ↦₆₄ 0#64) ∗
       HeapAt off ∗
       (d.mdp ↦ₛ d.md) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 280#64) ↦₃₂ w) ∗ F) post := by
  have hk := g.km
  have hp := g.kp
  have ha := g.am
  have h0 : Shake.Fpk24.VecOk 4#64 0 0 off 0 off :=
    ⟨by omega,by omega,by omega,by omega,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  refine Harness.Sha2.Sched.pre_eq ?_ (mask s d w g
    (((s.sp + 544#64) ↦₆₄ 0#64) ∗
       ((s.sp + 552#64) ↦₆₄ 4#64) ∗
       ((s.sp + 560#64) ↦₆₄ 0#64) ∗
       HeapAt off ∗
       (d.mdp ↦ₛ d.md) ∗
       stackFrameAt s.sp 112 ∗
       F) target post hpc hrun hal x5 x6 x20 x26 x28 x29 ?_)
  · frame_perm
  intro u up ur ua us ru cu
  obtain ⟨u8, u20, u21, u22, u26, u25, u27, u23, u24, u28, u19, u29⟩ := ru
  refine Harness.Sha2.Sched.pre_eq ?_ (b2b_loop (go_ok hmc) d.mdp d.md d.a d.k off (by omega)
    g.ap g.ml (by omega) heap g.md d.k [] 0 0 0 u 4#64 0#64 0 0 off
    (((s.sp + 280#64) ↦₃₂ BitVec.ofNat 32 (d.a)) ∗ F) target post (by simp) (by omega) h0 (by omega) (by simp) up ur ua
    u8 u20 u21 u22 u26 u25 u27 u23 u24 u28 ?_)
  · rw [us]
    simp only [VecMem,Shake.Fpk24.enc,List.flatMap_nil,pointsToBytes_nil,List.length_nil,Nat.mul_zero,
      Nat.sub_self,memRegion_zero,emp_sepConj,sepConj_assoc]
    try frame_perm
  intro t dp cap extra top hvec tp tr ta ts _ kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us)
    ((kt.1 26#5 (by decide)).trans u26) ((kt.1 28#5 (by decide)).trans u28) ((kt.1 19#5 (by decide)).trans u19) ((kt.2.1).trans u29)
    (kt.2.2.trans cu) dp cap extra top hvec)
  rw [us,VecMem,List.nil_append]
  have hh : Spec.base2bGo d.md d.a d.k 0 0 0 = d.digits := rfl
  simp only [hh,d.dl]
  ac_rfl

end Harness.Sha2.Fpk16
