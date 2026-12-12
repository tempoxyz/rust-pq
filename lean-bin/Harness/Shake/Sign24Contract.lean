/- Signing contract and exact partition of the caller and callee stacks. -/
import Harness.Shake.Sign24Digest
import Harness.Shake.Sign24Head
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start24

namespace Harness.Shake.Sign24

arm64_proof_prelude

def sign24Spec : Arm64.Spec (_root_.Spec.Params × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (p, outp, P, pm, msg, sk, addrnd, off) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = outp ∧ s0.readReg64 (.gpr 1#5) = P ∧
      s0.readReg64 (.gpr 2#5) = pm ∧ s0.readReg64 (.gpr 3#5) = BitVec.ofNat 64 msg.length ∧
      p.family = .shake ∧ p.n = 24 ∧ p.Valid ∧ sk.length = 96 ∧ addrnd.length = 24 ∧
      msg.length < 2 ^ 64 ∧
      Limits p (off + p.m)⌝ ∗
    Vfy16.PrmR P 24 p.m p.h p.d p.hp p.a p.k ∗ (pm ↦ₛ msg) ∗ (0x1244642#64 ↦ₛ sk) ∗
    (0x12446a2#64 ↦ₛ addrnd) ∗ memRegion outp 24 ∗
    Tables ∗ Xmss16.TreeTyp ∗ TypS ∗ rc ∗ HMsg24.HeapAt off ∗
    stackFrameAt s0.sp 10976
  post := fun (p, outp, _P, _pm, msg, sk, addrnd, _off) s0 _sf =>
    OutSig outp s0.sp (Sig24.signB p msg sk addrnd)

/-- sign24Spec at a fixed parameter set p, with FIPS 205's slh_sign_internal as the returned
signature. -/
def sign24SpecAt (p : _root_.Spec.Params) : Arm64.Spec (BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (outp, P, pm, msg, sk, addrnd, off) s0 =>
    sign24Spec.pre (p, outp, P, pm, msg, sk, addrnd, off) s0
  post := fun (outp, _P, _pm, msg, sk, addrnd, _off) s0 _sf =>
    OutSig outp s0.sp (_root_.Spec.slhSignInternal p msg sk addrnd)


theorem sk_eq (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 : BitVec 8) :
    ((0x1244642#64 ↦ₛ [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23]) ∗ (0x124465a#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23])) =
    SK48 (a1 ++ a0) (a3 ++ a2) (a5 ++ a4) (a7 ++ a6) (a9 ++ a8) (a11 ++ a10) (a13 ++ a12) (a15 ++ a14) (a17 ++ a16) (a19 ++ a18) (a21 ++ a20) (a23 ++ a22) (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) (c17 ++ c16) (c19 ++ c18) (c21 ++ c20) (c23 ++ c22) := by
  simp only [SK48, ← pointsToBytes2_eq_pointsTo16, pointsToBytes_cons, pointsToBytes_nil,
    sepConj_emp, BitVec.reduceAdd, sepConj_assoc]

theorem sk_split (sk : List (BitVec 8)) (hsk : sk.length = 96) :
    (0x1244642#64 ↦ₛ sk) =
    ((0x1244642#64 ↦ₛ sk.take 24) ∗ (0x124465a#64 ↦ₛ (sk.drop 24).take 24) ∗
     (0x1244672#64 ↦ₛ (sk.drop 48).take 24) ∗ (0x124468a#64 ↦ₛ sk.drop 72)) := by
  rw [pointsToBytes_partition 0x1244642#64 sk 24 (by omega),
    pointsToBytes_partition (0x1244642#64 + BitVec.ofNat 64 24) (sk.drop 24) 24 (by simp; omega),
    pointsToBytes_partition (0x1244642#64 + BitVec.ofNat 64 24 + BitVec.ofNat 64 24)
      ((sk.drop 24).drop 24) 24 (by simp; omega), List.drop_drop, List.drop_drop]
  simp only [BitVec.reduceAdd]

def Prep (sp : BitVec 64) : SepProp :=
  memRegion sp 8 ∗
  memRegion (sp + 8#64) 16 ∗
  memRegion (sp + 24#64) 8 ∗
  memRegion (sp + 32#64) 8 ∗
  memRegion (sp + 40#64) 8 ∗
  memRegion (sp + 48#64) 8 ∗
  memRegion (sp + 56#64) 8 ∗
  memRegion (sp + 64#64) 8 ∗
  memRegion (sp + 72#64) 8 ∗
  memRegion (sp + 80#64) 8 ∗
  memRegion (sp + 88#64) 8 ∗
  memRegion (sp + 96#64) 8 ∗
  memRegion (sp + 104#64) 4 ∗
  memRegion (sp + 108#64) 4 ∗
  memRegion (sp + 208#64) 32 ∗
  memRegion (sp + 240#64) 24 ∗
  memRegion (sp + 264#64) 24 ∗
  memRegion (sp + 288#64) 24 ∗
  memRegion (sp + 312#64) 24 ∗
  memRegion (sp + 336#64) 24 ∗
  memRegion (sp + 360#64) 8 ∗
  memRegion (sp + 368#64) 8 ∗
  memRegion (sp + 376#64) 8 ∗
  memRegion (sp + 384#64) 24 ∗
  memRegion (sp + 432#64) 4 ∗
  memRegion (sp + 436#64) 4 ∗
  memRegion (sp + 856#64) 8 ∗
  memRegion (sp + 864#64) 8 ∗
  memRegion (sp + 872#64) 8

set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem frame_mem (sp : BitVec 64) :
    memRegion sp 976 =
    (memRegion (sp + 880#64) 8 ∗
  memRegion (sp + 888#64) 8 ∗
  memRegion (sp + 896#64) 8 ∗
  memRegion (sp + 904#64) 8 ∗
  memRegion (sp + 912#64) 8 ∗
  memRegion (sp + 920#64) 8 ∗
  memRegion (sp + 928#64) 8 ∗
  memRegion (sp + 936#64) 8 ∗
  memRegion (sp + 944#64) 8 ∗
  memRegion (sp + 952#64) 8 ∗
  memRegion (sp + 960#64) 8 ∗
  memRegion (sp + 968#64) 8 ∗
  memRegion (sp + 112#64) 8 ∗
  memRegion (sp + 120#64) 8 ∗
  memRegion (sp + 128#64) 8 ∗
  memRegion (sp + 136#64) 8 ∗
  memRegion (sp + 144#64) 8 ∗
  memRegion (sp + 152#64) 8 ∗
  memRegion (sp + 160#64) 24 ∗
  memRegion (sp + 184#64) 24 ∗
  memRegion (sp + 440#64) 208 ∗
  memRegion (sp + 648#64) 208 ∗
  memRegion (sp + 408#64) 24 ∗ Prep sp) := by
  unfold Prep
  rw [memRegion_split' (b := sp) (N := 976) (n := 8) (k := 968) (b' := sp + 8#64) rfl rfl (by decide),
    memRegion_split' (b := sp + 8#64) (N := 968) (n := 16) (k := 952) (b' := sp + 24#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 24#64) (N := 952) (n := 8) (k := 944) (b' := sp + 32#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 32#64) (N := 944) (n := 8) (k := 936) (b' := sp + 40#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 40#64) (N := 936) (n := 8) (k := 928) (b' := sp + 48#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 48#64) (N := 928) (n := 8) (k := 920) (b' := sp + 56#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 56#64) (N := 920) (n := 8) (k := 912) (b' := sp + 64#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 64#64) (N := 912) (n := 8) (k := 904) (b' := sp + 72#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 72#64) (N := 904) (n := 8) (k := 896) (b' := sp + 80#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 80#64) (N := 896) (n := 8) (k := 888) (b' := sp + 88#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 88#64) (N := 888) (n := 8) (k := 880) (b' := sp + 96#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 96#64) (N := 880) (n := 8) (k := 872) (b' := sp + 104#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 104#64) (N := 872) (n := 4) (k := 868) (b' := sp + 108#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 108#64) (N := 868) (n := 4) (k := 864) (b' := sp + 112#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 112#64) (N := 864) (n := 8) (k := 856) (b' := sp + 120#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 120#64) (N := 856) (n := 8) (k := 848) (b' := sp + 128#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 128#64) (N := 848) (n := 8) (k := 840) (b' := sp + 136#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 136#64) (N := 840) (n := 8) (k := 832) (b' := sp + 144#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 144#64) (N := 832) (n := 8) (k := 824) (b' := sp + 152#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 152#64) (N := 824) (n := 8) (k := 816) (b' := sp + 160#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 160#64) (N := 816) (n := 24) (k := 792) (b' := sp + 184#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 184#64) (N := 792) (n := 24) (k := 768) (b' := sp + 208#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 208#64) (N := 768) (n := 32) (k := 736) (b' := sp + 240#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 240#64) (N := 736) (n := 24) (k := 712) (b' := sp + 264#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 264#64) (N := 712) (n := 24) (k := 688) (b' := sp + 288#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 288#64) (N := 688) (n := 24) (k := 664) (b' := sp + 312#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 312#64) (N := 664) (n := 24) (k := 640) (b' := sp + 336#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 336#64) (N := 640) (n := 24) (k := 616) (b' := sp + 360#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 360#64) (N := 616) (n := 8) (k := 608) (b' := sp + 368#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 368#64) (N := 608) (n := 8) (k := 600) (b' := sp + 376#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 376#64) (N := 600) (n := 8) (k := 592) (b' := sp + 384#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 384#64) (N := 592) (n := 24) (k := 568) (b' := sp + 408#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 408#64) (N := 568) (n := 24) (k := 544) (b' := sp + 432#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 432#64) (N := 544) (n := 4) (k := 540) (b' := sp + 436#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 436#64) (N := 540) (n := 4) (k := 536) (b' := sp + 440#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 440#64) (N := 536) (n := 208) (k := 328) (b' := sp + 648#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 648#64) (N := 328) (n := 208) (k := 120) (b' := sp + 856#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 856#64) (N := 120) (n := 8) (k := 112) (b' := sp + 864#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 864#64) (N := 112) (n := 8) (k := 104) (b' := sp + 872#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 872#64) (N := 104) (n := 8) (k := 96) (b' := sp + 880#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 880#64) (N := 96) (n := 8) (k := 88) (b' := sp + 888#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 888#64) (N := 88) (n := 8) (k := 80) (b' := sp + 896#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 896#64) (N := 80) (n := 8) (k := 72) (b' := sp + 904#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 904#64) (N := 72) (n := 8) (k := 64) (b' := sp + 912#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 912#64) (N := 64) (n := 8) (k := 56) (b' := sp + 920#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 920#64) (N := 56) (n := 8) (k := 48) (b' := sp + 928#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 928#64) (N := 48) (n := 8) (k := 40) (b' := sp + 936#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 936#64) (N := 40) (n := 8) (k := 32) (b' := sp + 944#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 944#64) (N := 32) (n := 8) (k := 24) (b' := sp + 952#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 952#64) (N := 24) (n := 8) (k := 16) (b' := sp + 960#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 960#64) (N := 16) (n := 8) (k := 8) (b' := sp + 968#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

theorem reuse (sp : BitVec 64) :
    (Prep sp ∗ memRegion (sp + 440#64) 208 ∗ memRegion (sp + 648#64) 208 ∗ memRegion (sp + 408#64) 24) =
    (memRegion (sp + 64#64) 8 ∗ DecIn sp ∗ Flex sp ∗
     memRegion (sp + 8#64) 16 ∗ memRegion (sp + 436#64) 4) := by
  unfold Prep DecIn Flex TailPad
  rw [memRegion_split' (b := sp + 440#64) (N := 208) (n := 32) (k := 176) (b' := sp + 472#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 648#64) (N := 208) (n := 24) (k := 184) (b' := sp + 672#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 672#64) (N := 184) (n := 8) (k := 176) (b' := sp + 680#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

end Harness.Shake.Sign24
