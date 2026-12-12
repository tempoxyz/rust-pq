/- Signing contract and exact partition of the caller and callee stacks. -/
import Harness.Shake.Sign32Digest
import Harness.Shake.Sign32Head
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

def sign32Spec : Arm64.Spec (_root_.Spec.Params × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (p, outp, P, pm, msg, sk, addrnd, off) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = outp ∧ s0.readReg64 (.gpr 1#5) = P ∧
      s0.readReg64 (.gpr 2#5) = pm ∧ s0.readReg64 (.gpr 3#5) = BitVec.ofNat 64 msg.length ∧
      p.family = .shake ∧ p.n = 32 ∧ p.Valid ∧ sk.length = 128 ∧ addrnd.length = 32 ∧
      msg.length < 2 ^ 64 ∧
      Limits p (off + p.m)⌝ ∗
    Vfy16.PrmR P 32 p.m p.h p.d p.hp p.a p.k ∗ (pm ↦ₛ msg) ∗ (0x1244642#64 ↦ₛ sk) ∗
    (0x12446c2#64 ↦ₛ addrnd) ∗ memRegion outp 24 ∗
    Tables ∗ Xmss16.TreeTyp ∗ TypS ∗ rc ∗ HMsg32.HeapAt off ∗
    stackFrameAt s0.sp 11056
  post := fun (p, outp, _P, _pm, msg, sk, addrnd, _off) s0 _sf =>
    OutSig outp s0.sp (Sig32.signB p msg sk addrnd)

/-- sign32Spec at a fixed parameter set p, with FIPS 205's slh_sign_internal as the returned
signature. -/
def sign32SpecAt (p : _root_.Spec.Params) : Arm64.Spec (BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (outp, P, pm, msg, sk, addrnd, off) s0 =>
    sign32Spec.pre (p, outp, P, pm, msg, sk, addrnd, off) s0
  post := fun (outp, _P, _pm, msg, sk, addrnd, _off) s0 _sf =>
    OutSig outp s0.sp (_root_.Spec.slhSignInternal p msg sk addrnd)


theorem sk_eq (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 : BitVec 8) :
    ((0x1244642#64 ↦ₛ [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31]) ∗ (0x1244662#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31])) =
    SK64 (a1 ++ a0) (a3 ++ a2) (a5 ++ a4) (a7 ++ a6) (a9 ++ a8) (a11 ++ a10) (a13 ++ a12) (a15 ++ a14) (a17 ++ a16) (a19 ++ a18) (a21 ++ a20) (a23 ++ a22) (a25 ++ a24) (a27 ++ a26) (a29 ++ a28) (a31 ++ a30) (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) (c17 ++ c16) (c19 ++ c18) (c21 ++ c20) (c23 ++ c22) (c25 ++ c24) (c27 ++ c26) (c29 ++ c28) (c31 ++ c30) := by
  simp only [SK64, ← pointsToBytes2_eq_pointsTo16, pointsToBytes_cons, pointsToBytes_nil,
    sepConj_emp, BitVec.reduceAdd, sepConj_assoc]

theorem sk_split (sk : List (BitVec 8)) (hsk : sk.length = 128) :
    (0x1244642#64 ↦ₛ sk) =
    ((0x1244642#64 ↦ₛ sk.take 32) ∗ (0x1244662#64 ↦ₛ (sk.drop 32).take 32) ∗
     (0x1244682#64 ↦ₛ (sk.drop 64).take 32) ∗ (0x12446a2#64 ↦ₛ sk.drop 96)) := by
  rw [pointsToBytes_partition 0x1244642#64 sk 32 (by omega),
    pointsToBytes_partition (0x1244642#64 + BitVec.ofNat 64 32) (sk.drop 32) 32 (by simp; omega),
    pointsToBytes_partition (0x1244642#64 + BitVec.ofNat 64 32 + BitVec.ofNat 64 32)
      ((sk.drop 32).drop 32) 32 (by simp; omega), List.drop_drop, List.drop_drop]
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
  memRegion (sp + 104#64) 8 ∗
  memRegion (sp + 112#64) 8 ∗
  memRegion (sp + 120#64) 4 ∗
  memRegion (sp + 124#64) 4 ∗
  memRegion (sp + 248#64) 32 ∗
  memRegion (sp + 280#64) 32 ∗
  memRegion (sp + 312#64) 32 ∗
  memRegion (sp + 344#64) 24 ∗
  memRegion (sp + 368#64) 32 ∗
  memRegion (sp + 400#64) 24 ∗
  memRegion (sp + 424#64) 8 ∗
  memRegion (sp + 432#64) 8 ∗
  memRegion (sp + 440#64) 8 ∗
  memRegion (sp + 448#64) 32 ∗
  memRegion (sp + 480#64) 8 ∗
  memRegion (sp + 488#64) 8 ∗
  memRegion (sp + 496#64) 8 ∗
  memRegion (sp + 504#64) 4 ∗
  memRegion (sp + 508#64) 4

set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem frame_mem (sp : BitVec 64) :
    memRegion sp 1056 =
    (memRegion (sp + 960#64) 8 ∗
  memRegion (sp + 968#64) 8 ∗
  memRegion (sp + 976#64) 8 ∗
  memRegion (sp + 984#64) 8 ∗
  memRegion (sp + 992#64) 8 ∗
  memRegion (sp + 1000#64) 8 ∗
  memRegion (sp + 1008#64) 8 ∗
  memRegion (sp + 1016#64) 8 ∗
  memRegion (sp + 1024#64) 8 ∗
  memRegion (sp + 1032#64) 8 ∗
  memRegion (sp + 1040#64) 8 ∗
  memRegion (sp + 1048#64) 8 ∗
  memRegion (sp + 128#64) 8 ∗
  memRegion (sp + 136#64) 8 ∗
  memRegion (sp + 144#64) 8 ∗
  memRegion (sp + 152#64) 8 ∗
  memRegion (sp + 160#64) 8 ∗
  memRegion (sp + 168#64) 8 ∗
  memRegion (sp + 176#64) 8 ∗
  memRegion (sp + 184#64) 8 ∗
  memRegion (sp + 192#64) 32 ∗
  memRegion (sp + 224#64) 24 ∗
  memRegion (sp + 512#64) 208 ∗
  memRegion (sp + 720#64) 208 ∗
  memRegion (sp + 928#64) 32 ∗ Prep sp) := by
  unfold Prep
  rw [memRegion_split' (b := sp) (N := 1056) (n := 8) (k := 1048) (b' := sp + 8#64) rfl rfl (by decide),
    memRegion_split' (b := sp + 8#64) (N := 1048) (n := 16) (k := 1032) (b' := sp + 24#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 24#64) (N := 1032) (n := 8) (k := 1024) (b' := sp + 32#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 32#64) (N := 1024) (n := 8) (k := 1016) (b' := sp + 40#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 40#64) (N := 1016) (n := 8) (k := 1008) (b' := sp + 48#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 48#64) (N := 1008) (n := 8) (k := 1000) (b' := sp + 56#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 56#64) (N := 1000) (n := 8) (k := 992) (b' := sp + 64#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 64#64) (N := 992) (n := 8) (k := 984) (b' := sp + 72#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 72#64) (N := 984) (n := 8) (k := 976) (b' := sp + 80#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 80#64) (N := 976) (n := 8) (k := 968) (b' := sp + 88#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 88#64) (N := 968) (n := 8) (k := 960) (b' := sp + 96#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 96#64) (N := 960) (n := 8) (k := 952) (b' := sp + 104#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 104#64) (N := 952) (n := 8) (k := 944) (b' := sp + 112#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 112#64) (N := 944) (n := 8) (k := 936) (b' := sp + 120#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 120#64) (N := 936) (n := 4) (k := 932) (b' := sp + 124#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 124#64) (N := 932) (n := 4) (k := 928) (b' := sp + 128#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 128#64) (N := 928) (n := 8) (k := 920) (b' := sp + 136#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 136#64) (N := 920) (n := 8) (k := 912) (b' := sp + 144#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 144#64) (N := 912) (n := 8) (k := 904) (b' := sp + 152#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 152#64) (N := 904) (n := 8) (k := 896) (b' := sp + 160#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 160#64) (N := 896) (n := 8) (k := 888) (b' := sp + 168#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 168#64) (N := 888) (n := 8) (k := 880) (b' := sp + 176#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 176#64) (N := 880) (n := 8) (k := 872) (b' := sp + 184#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 184#64) (N := 872) (n := 8) (k := 864) (b' := sp + 192#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 192#64) (N := 864) (n := 32) (k := 832) (b' := sp + 224#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 224#64) (N := 832) (n := 24) (k := 808) (b' := sp + 248#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 248#64) (N := 808) (n := 32) (k := 776) (b' := sp + 280#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 280#64) (N := 776) (n := 32) (k := 744) (b' := sp + 312#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 312#64) (N := 744) (n := 32) (k := 712) (b' := sp + 344#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 344#64) (N := 712) (n := 24) (k := 688) (b' := sp + 368#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 368#64) (N := 688) (n := 32) (k := 656) (b' := sp + 400#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 400#64) (N := 656) (n := 24) (k := 632) (b' := sp + 424#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 424#64) (N := 632) (n := 8) (k := 624) (b' := sp + 432#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 432#64) (N := 624) (n := 8) (k := 616) (b' := sp + 440#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 440#64) (N := 616) (n := 8) (k := 608) (b' := sp + 448#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 448#64) (N := 608) (n := 32) (k := 576) (b' := sp + 480#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 480#64) (N := 576) (n := 8) (k := 568) (b' := sp + 488#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 488#64) (N := 568) (n := 8) (k := 560) (b' := sp + 496#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 496#64) (N := 560) (n := 8) (k := 552) (b' := sp + 504#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 504#64) (N := 552) (n := 4) (k := 548) (b' := sp + 508#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 508#64) (N := 548) (n := 4) (k := 544) (b' := sp + 512#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 512#64) (N := 544) (n := 208) (k := 336) (b' := sp + 720#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 720#64) (N := 336) (n := 208) (k := 128) (b' := sp + 928#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 928#64) (N := 128) (n := 32) (k := 96) (b' := sp + 960#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 960#64) (N := 96) (n := 8) (k := 88) (b' := sp + 968#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 968#64) (N := 88) (n := 8) (k := 80) (b' := sp + 976#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 976#64) (N := 80) (n := 8) (k := 72) (b' := sp + 984#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 984#64) (N := 72) (n := 8) (k := 64) (b' := sp + 992#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 992#64) (N := 64) (n := 8) (k := 56) (b' := sp + 1000#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 1000#64) (N := 56) (n := 8) (k := 48) (b' := sp + 1008#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 1008#64) (N := 48) (n := 8) (k := 40) (b' := sp + 1016#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 1016#64) (N := 40) (n := 8) (k := 32) (b' := sp + 1024#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 1024#64) (N := 32) (n := 8) (k := 24) (b' := sp + 1032#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 1032#64) (N := 24) (n := 8) (k := 16) (b' := sp + 1040#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 1040#64) (N := 16) (n := 8) (k := 8) (b' := sp + 1048#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

theorem reuse (sp : BitVec 64) :
    (Prep sp ∗ memRegion (sp + 512#64) 208 ∗ memRegion (sp + 720#64) 208 ∗ memRegion (sp + 928#64) 32) =
    (memRegion (sp + 88#64) 8 ∗ DecIn sp ∗ Flex sp ∗
     memRegion (sp + 8#64) 16 ∗ memRegion (sp + 508#64) 4) := by
  unfold Prep DecIn Flex TailPad
  rw [memRegion_split' (b := sp + 512#64) (N := 208) (n := 32) (k := 176) (b' := sp + 544#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 720#64) (N := 208) (n := 24) (k := 184) (b' := sp + 744#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := sp + 744#64) (N := 184) (n := 8) (k := 176) (b' := sp + 752#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

end Harness.Shake.Sign32
