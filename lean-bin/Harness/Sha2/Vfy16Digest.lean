import Harness.Sha2.Vfy16Code
import Harness.Sha2.Vfy16Mask
import Harness.Sha2.Vfy16Read
import Harness.Sha2.Vfy16Split
import Harness.Sha2.Xpk16Ok
import Harness.Shake.Ht16Loop
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Fpk16Ok
import Harness.Sha2.Kg16Ok
import Harness.Sha2.SeedCtx16Ok
import Harness.Shake.Vfy16Blk
import Harness.Shake.Params16
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Vfy16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16
arm64_proof_prelude


open Harness.Shake.Ht16 (Used heap_acc trunc64)

open Harness.Sha2.Forest (Args Good)

open Harness.Shake.Vfy16 (subN ult_false w32_of w64_of32)

open Harness.Shake.Vfy16 (PrmR lsl_lsr mask_eq neg_sh ForsTyp treeB leafB)


set_option maxHeartbeats 40000000 in
set_option maxRecDepth 60000 in
/-- Decode the two big-endian slices, form the FORS address and reach
the call that computes the cached compression states from the public seed. -/
theorem decode (s : State) (p : _root_.Spec.Params) (v : Profile p) (P dp : BitVec 64) (dg : List (BitVec 8)) (c4 c5 c7 : BitVec 16) (z80 z88 z32 z40 z144 z152 : BitVec 64) (z160 z164 z168 z28 : BitVec 32) (size : dg.length = p.m)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233614#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.k)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 p.a)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 p.forsSigBytes)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.zeroExtend 64 c5)
    (x25 : s.readReg64 (.gpr 25#5) = P)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 c4)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 c7)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.sigBytes)
    (next : ∀ u : State, u.pc = 0x216568#64 → u.status = .Running → u.spAligned = true → u.sp = s.sp →
      u.readReg64 .lr = 0x2336ec#64 →
      u.readReg64 (.gpr 0#5) = (s.sp + 176#64) →
      u.readReg64 (.gpr 1#5) = 0x1244642#64 →
      u.readReg64 (.gpr 19#5) = BitVec.ofNat 64 p.hp →
      u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.xmssSigBytes →
      u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.k →
      u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 p.a →
      u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 p.forsSigBytes →
      u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (treeB p dg) →
      u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (leafB p dg) →
      u.readReg64 (.gpr 26#5) = 18446744073709551615#64 <<< ((BitVec.ofNat 64 p.hp).toNat % 64) →
      u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (p.forsSigBytes+16) →
      u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 p.d →
      u.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.sigBytes → calleeSavedVRegs u = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target u
      (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((s.sp + 128#64) ↦₆₄ dp) ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       (dp ↦ₛ dg) ∗
       ((s.sp + 80#64) ↦₆₄ dp) ∗
       ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 p.mdBytes) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.zeroExtend 64 c4) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 c5) ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 (treeB p dg)) ∗
       ((s.sp + 152#64) ↦₆₄ 0x300000000#64) ∗
       ((s.sp + 160#64) ↦₃₂ BitVec.ofNat 32 (leafB p dg)) ∗
       ((s.sp + 164#64) ↦₃₂ 0#32) ∗
       ((s.sp + 168#64) ↦₃₂ 0#32) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.zeroExtend 32 c7) ∗
       ForsTyp ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((s.sp + 128#64) ↦₆₄ dp) ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       (dp ↦ₛ dg) ∗
       ((s.sp + 80#64) ↦₆₄ z80) ∗
       ((s.sp + 88#64) ↦₆₄ z88) ∗
       ((s.sp + 32#64) ↦₆₄ z32) ∗
       ((s.sp + 40#64) ↦₆₄ z40) ∗
       ((s.sp + 144#64) ↦₆₄ z144) ∗
       ((s.sp + 152#64) ↦₆₄ z152) ∗
       ((s.sp + 160#64) ↦₃₂ z160) ∗
       ((s.sp + 164#64) ↦₃₂ z164) ∗
       ((s.sp + 168#64) ↦₃₂ z168) ∗
       ((s.sp + 28#64) ↦₃₂ z28) ∗
       ForsTyp ∗ F) post := by
  have v0 := v.valid
  have hp := v0.hp_pos
  have hp9 := v0.hp_le
  have tr := v0.tree_le
  have hg := Nat.mul_le_mul_right p.hp v0.d_ge
  have heq := v0.h_eq
  have apos : 0 < p.h-p.hp := by omega
  have ma := v0.a_le
  have mk := v0.k_le
  have ml := v.m1
  have hm := v0.m_eq
  have mul := Nat.mul_le_mul ma mk
  have md : (p.a*p.k+7)/8 = p.mdBytes := by rw [_root_.Spec.Params.mdBytes,Nat.mul_comm]
  have tb : (p.h-p.hp+7)/8 = p.treeBytes := by rw [_root_.Spec.Params.treeBytes,Shake.Vfy16.hdiv p v0]
  have lb : (p.hp+7)/8 = p.leafBytes := by rw [_root_.Spec.Params.leafBytes,Shake.Vfy16.hdiv p v0]
  have cm : 0 < p.treeBytes := by omega
  have cl : 0 < p.leafBytes := by omega
  refine vdigA s P dp p.m p.h p.hp p.a p.k (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) _ target post hpc hrun hal x25 x22 x21 x19 ?_
  intro s1 p1 r1 a1 sp1 g16 g15 g8 g9 g10 g11 g12 g13 k1
  rw [md] at g15 g10 g13
  rw [tb] at g10 g12
  refine Harness.Sha2.Sched.pre_eq ?_ (loop1 dp dg p.mdBytes p.treeBytes 0 s1
    (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((s.sp + 128#64) ↦₆₄ dp) ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       ((s.sp + 80#64) ↦₆₄ z80) ∗
       ((s.sp + 88#64) ↦₆₄ z88) ∗
       ((s.sp + 32#64) ↦₆₄ z32) ∗
       ((s.sp + 40#64) ↦₆₄ z40) ∗
       ((s.sp + 144#64) ↦₆₄ z144) ∗
       ((s.sp + 152#64) ↦₆₄ z152) ∗
       ((s.sp + 160#64) ↦₃₂ z160) ∗
       ((s.sp + 164#64) ↦₃₂ z164) ∗
       ((s.sp + 168#64) ↦₃₂ z168) ∗
       ((s.sp + 28#64) ↦₃₂ z28) ∗
       ForsTyp ∗
       F) target post cm (by omega) (by omega) p1 r1 a1
    g13 g12 (by rw [g9];simp) ?_)
  · frame_perm
  intro s2 p2 r2 a2 sp2 m9 k2
  have h2 := sp2.trans sp1
  refine Harness.Sha2.Sched.pre_eq ?_ (vdigB s2 dp p.m (p.mdBytes+p.treeBytes) p.hp p.mdBytes
    z80 z88 z32 z40 (by omega) (by omega) (by omega) (by omega) (by omega)
    (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((s.sp + 128#64) ↦₆₄ dp) ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       (dp ↦ₛ dg) ∗
       ((s.sp + 144#64) ↦₆₄ z144) ∗
       ((s.sp + 152#64) ↦₆₄ z152) ∗
       ((s.sp + 160#64) ↦₃₂ z160) ∗
       ((s.sp + 164#64) ↦₃₂ z164) ∗
       ((s.sp + 168#64) ↦₃₂ z168) ∗
       ((s.sp + 28#64) ↦₃₂ z28) ∗
       ForsTyp ∗
       F) target post p2 r2 a2
    ((k2.1 19#5 (by decide)).trans ((k1.1 19#5 (by decide)).trans x19)) ((k2.1 10#5 (by decide)).trans g10) ((k2.1 11#5 (by decide)).trans g11)
    ((k2.1 16#5 (by decide)).trans g16) ((k2.1 15#5 (by decide)).trans g15) ?_)
  · rw [h2];frame_perm
  intro s3 p3 r3 a3 sp3 m10 m11 m12 k3
  rw [lb] at m12
  rw [h2 , ((k2.1 26#5 (by decide)).trans ((k1.1 26#5 (by decide)).trans x26)), ((k2.1 24#5 (by decide)).trans ((k1.1 24#5 (by decide)).trans x24))]
  refine Harness.Sha2.Sched.pre_eq ?_ (loop2 dp dg (p.mdBytes+p.treeBytes) p.leafBytes 0 s3
    (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((s.sp + 128#64) ↦₆₄ dp) ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       ((s.sp + 80#64) ↦₆₄ dp) ∗
       ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 p.mdBytes) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.zeroExtend 64 c4) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 c5) ∗
       ((s.sp + 144#64) ↦₆₄ z144) ∗
       ((s.sp + 152#64) ↦₆₄ z152) ∗
       ((s.sp + 160#64) ↦₃₂ z160) ∗
       ((s.sp + 164#64) ↦₃₂ z164) ∗
       ((s.sp + 168#64) ↦₃₂ z168) ∗
       ((s.sp + 28#64) ↦₃₂ z28) ∗
       ForsTyp ∗
       F)
    target post cl (by omega) (by omega) p3 r3 a3 m10 m12 (by rw [m11];simp) ?_)
  · frame_perm
  intro s4 p4 r4 a4 sp4 n11 k4
  have h4 := sp4.trans (sp3.trans h2)
  rw [Nat.zero_add] at m9 n11
  refine Harness.Sha2.Sched.pre_eq ?_ (mask s4 p v
    (_root_.Spec.toInt ((dg.drop p.mdBytes).take p.treeBytes) % 2 ^ 64) (_root_.Spec.toInt ((dg.drop (p.mdBytes+p.treeBytes)).take p.leafBytes) % 2 ^ 64)  c7 z144 z152 z160 z164 z168 z28
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((s.sp + 128#64) ↦₆₄ dp) ∗
       ((s.sp + 136#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       (dp ↦ₛ dg) ∗
       ((s.sp + 80#64) ↦₆₄ dp) ∗
       ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 p.mdBytes) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.zeroExtend 64 c4) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 c5) ∗
       F) target post p4 r4 a4 ((k4.1 8#5 (by decide)).trans ((k3.1 8#5 (by decide)).trans ((k2.1 8#5 (by decide)).trans g8)))
    ((k4.1 9#5 (by decide)).trans ((k3.1 9#5 (by decide)).trans m9)) n11
    ((k4.1 19#5 (by decide)).trans ((k3.1 19#5 (by decide)).trans ((k2.1 19#5 (by decide)).trans ((k1.1 19#5 (by decide)).trans x19))))
    ((k4.1 20#5 (by decide)).trans ((k3.1 20#5 (by decide)).trans ((k2.1 20#5 (by decide)).trans ((k1.1 20#5 (by decide)).trans x20))))
    ((k4.1 21#5 (by decide)).trans ((k3.1 21#5 (by decide)).trans ((k2.1 21#5 (by decide)).trans ((k1.1 21#5 (by decide)).trans x21))))
    ((k4.1 22#5 (by decide)).trans ((k3.1 22#5 (by decide)).trans ((k2.1 22#5 (by decide)).trans ((k1.1 22#5 (by decide)).trans x22))))
    ((k4.1 23#5 (by decide)).trans ((k3.1 23#5 (by decide)).trans ((k2.1 23#5 (by decide)).trans ((k1.1 23#5 (by decide)).trans x23))))
    ((k4.1 27#5 (by decide)).trans ((k3.1 27#5 (by decide)).trans ((k2.1 27#5 (by decide)).trans ((k1.1 27#5 (by decide)).trans x27))))
    ((k4.1 28#5 (by decide)).trans ((k3.1 28#5 (by decide)).trans ((k2.1 28#5 (by decide)).trans ((k1.1 28#5 (by decide)).trans x28))))
    ((k4.1 29#5 (by decide)).trans ((k3.1 29#5 (by decide)).trans ((k2.1 29#5 (by decide)).trans ((k1.1 29#5 (by decide)).trans x29)))) ?_)
  · rw [h4];frame_perm
  intro u up ur ua us lr u0 u1 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 cu
  rw [h4] at us u0 ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next u up ur ua us lr u0 u1 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 (cu.trans (k4.2.2.trans (k3.2.2.trans (k2.2.2.trans k1.2.2)))))
  simp only [treeB,leafB];frame_perm

end Harness.Sha2.Vfy16
