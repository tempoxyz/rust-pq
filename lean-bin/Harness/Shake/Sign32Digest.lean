/- Connect H_msg to the FORS and hypertree indices and the complete signing loop. -/
import Harness.Shake.Sign32Indices
import Harness.Shake.Sign32Dig
import Harness.Shake.Sign32Blk2
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.SignWide

def Flex (sp : BitVec 64) : SepProp :=
  memRegion sp 8 ∗ memRegion (sp + 80#64) 8 ∗
  memRegion (sp + 64#64) 8 ∗
  memRegion (sp + 480#64) 8 ∗
  memRegion (sp + 488#64) 8 ∗
  memRegion (sp + 496#64) 8 ∗
  memRegion (sp + 56#64) 8 ∗
  memRegion (sp + 96#64) 8 ∗
  memRegion (sp + 104#64) 8 ∗ memRegion (sp + 120#64) 4 ∗
  memRegion (sp + 312#64) 32 ∗ memRegion (sp + 344#64) 24 ∗ memRegion (sp + 368#64) 32 ∗
  memRegion (sp + 24#64) 8 ∗
  memRegion (sp + 32#64) 8 ∗
  memRegion (sp + 40#64) 8 ∗
  memRegion (sp + 48#64) 8 ∗
  memRegion (sp + 424#64) 8 ∗
  memRegion (sp + 432#64) 8 ∗
  memRegion (sp + 440#64) 8 ∗
  memRegion (sp + 400#64) 24 ∗
  memRegion (sp + 448#64) 32 ∗
  memRegion (sp + 124#64) 4 ∗
  memRegion (sp + 752#64) 176 ∗
  memRegion (sp + 504#64) 4 ∗
  memRegion (sp + 544#64) 176 ∗ TailPad sp ∗ memRegion (sp + 512#64) 32

def Limits (p : _root_.Spec.Params) (off : Nat) : Prop :=
  32 + p.k * (32 + 32*p.a) + p.d * xl p.hp < 65536 ∧
  off + 48*p.k + 400 + 7 * (p.k * (32 + 32*p.a)) + htCost p.hp p.d + p.d*xl p.hp ≤ 0x1000000

def SignResult (p : _root_.Spec.Params) (seed sk R D : List (BitVec 8)) :=
  assemble seed sk R (D.take p.mdBytes) (Vfy16.treeB p D) (Vfy16.leafB p D) p.hp p.d p.a p.k

set_option maxRecDepth 60000 in
set_option maxHeartbeats 64000000 in
theorem digest (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x2307a8#64 Thash32.thash32Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x22600c#64 WDig32.wdig32Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x231414#64 (Xmss32.xmss32Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x231500#64 Xpk32.xpk32Spec)
    (hfpk : subroutine_ok Harness.Text.textProg 0x230a14#64 Fpk32.fpk32Spec) (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x230904#64 (Fors32.fors32Spec z))
    (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (s0 sf : State) (outp P dp : BitVec 64)
    (seed sk R D : List (BitVec 8)) (hseed : seed.length = 32) (hsk : sk.length = 32)
    (hR : R.length = 32) (p : _root_.Spec.Params) (off : Nat) (hv : p.Valid)
    (hDl : D.length = p.m) (bound : Limits p off) (F R0 : SepProp)
    (pc : sf.pc = 0x22f97c#64) (run : sf.status = .Running) (frame : InFrame s0 sf)
    (al : sf.spAligned = true) (g22 : sf.readReg64 (.gpr 23#5) = 0x1244682#64)
    (g24 : sf.readReg64 (.gpr 24#5) = outp) (g28 : sf.readReg64 (.gpr 28#5) = P) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) sf
      (memRegion (sf.sp + 88#64) 8 ∗ Vfy16.PrmR P 32 p.m p.h p.d p.hp p.a p.k ∗
       ((sf.sp + 232#64) ↦₆₄ dp) ∗ ((sf.sp + 240#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       (dp ↦ₛ D) ∗ DecIn sf.sp ∗ (0x1244682#64 ↦ₛ seed) ∗ TypS ∗ Flex sf.sp ∗
       ((sf.sp + 128#64) ↦ₛ sk) ∗ ((sf.sp + 192#64) ↦ₛ R) ∗
       SavedAt s0 ∗ memRegion outp 24 ∗ Tables ∗ rc ∗ Xmss16.TreeTyp ∗ HeapAt off ∗
       stackFrameAt sf.sp 10000 ∗ F)
      (Done s0 outp (SignResult p seed sk R D) R0) := by
  have hmd : p.mdBytes = (p.a * p.k + 7) / 8 := by
    unfold _root_.Spec.Params.mdBytes; rw [Nat.mul_comm]
  have htb : p.treeBytes = (p.h - p.hp + 7) / 8 := by
    unfold _root_.Spec.Params.treeBytes; rw [Vfy16.hdiv p hv]
  have hlb : p.leafBytes = (p.hp + 7) / 8 := by
    unfold _root_.Spec.Params.leafBytes; rw [Vfy16.hdiv p hv]
  have hmeq : p.m = (p.a * p.k + 7) / 8 + (p.h - p.hp + 7) / 8 + (p.hp + 7) / 8 := by
    rw [hv.m_eq, hmd, htb, hlb]
  have hd2 := hv.d_ge
  have hd22 := hv.d_le
  have hp1 := hv.hp_pos
  have hp9 := hv.hp_le
  have ha1 := hv.a_pos
  have ha14 := hv.a_le
  have hk1 := hv.k_pos
  have hk35 := hv.k_le
  have hhe := hv.h_eq
  have hak : p.a * p.k ≤ 14 * 35 := Nat.mul_le_mul ha14 hk35
  have hhB : p.h ≤ 22 * 9 := by rw [hhe]; exact Nat.mul_le_mul hd22 hp9
  have hh2 : 2 * p.hp ≤ p.h := by rw [hhe]; exact Nat.mul_le_mul_right _ hd2
  have hm0 : 0 < p.m := by rw [hmeq]; omega
  refine open8 fun hold => ?_
  wp_reframe [(P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h, (P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 p.hp,
    (P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 p.a, (P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 p.k,
    (sf.sp + 232#64) ↦₆₄ dp, (sf.sp + 240#64) ↦₆₄ BitVec.ofNat 64 p.m,
    (sf.sp + 88#64) ↦₆₄ hold]
  simp only [sepConj_assoc]
  refine sdigA sf P dp hold p.m p.h p.hp p.a p.k (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ _ _ pc run al g28 ?_
  intro s2 hpc2 hrun2 hal2 hsp2 d8 d9 d10 d11 d12 d13 d25 d26 d27 d28 d29 hk2
  wp_reframe [dp ↦ₛ D]
  refine dt dp D ((p.a * p.k + 7) / 8) ((p.h - p.hp + 7) / 8) 0 s2 _ _ _
    (by omega) (by omega) (by omega) hpc2 hrun2 hal2 d13 d12 (by rw [d9, List.take_zero]) ?_
  intro s3 hpc3 hrun3 hal3 hsp3 d9' hk3
  refine sdigB s3 dp D ((p.a * p.k + 7) / 8 + (p.h - p.hp + 7) / 8) p.m p.hp
    (by omega) (by omega) (by omega) (by omega) _ _ _ hpc3 hrun3 hal3
    (by rw [hk3.1 10#5 (by decide), d10]) (by rw [hk3.1 11#5 (by decide), d11])
    (by rw [hk3.1 28#5 (by decide), d28]) (by rw [hk3.1 21#5 (by decide), d29]) ?_
  intro s4 hpc4 hrun4 hal4 hsp4 d10' d11' d12' hk4
  refine dl dp D ((p.a * p.k + 7) / 8 + (p.h - p.hp + 7) / 8)
    ((p.hp + 7) / 8) 0 s4 _ _ _ (by omega) (by omega) (by omega) hpc4 hrun4 hal4 d10' d12' d11' ?_
  intro s5 hpc5 hrun5 hal5 hsp5 d11'' hk5
  have esp : sf.sp = s5.sp := by rw [hsp5, hsp4, hsp3, hsp2]
  have hx8 : s5.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (p.h - p.hp) := by
    rw [hk5.1 9#5 (by decide), hk4.1 9#5 (by decide), hk3.1 9#5 (by decide), d8]
  have hx9 := d9'
  rw [← hk4.1 8#5 (by decide), ← hk5.1 8#5 (by decide)] at hx9
  have hx22 : s5.readReg64 (.gpr 23#5) = 0x1244682#64 := by
    rw [hk5.1 23#5 (by decide), hk4.1 23#5 (by decide), hk3.1 23#5 (by decide),
      hk2.1 23#5 (by decide), g22]
  have hx25 : s5.readReg64 (.gpr 25#5) = BitVec.ofNat 64 p.k := by
    rw [hk5.1 25#5 (by decide), hk4.1 25#5 (by decide), hk3.1 25#5 (by decide), d25]
  have hx29 : s5.readReg64 (.gpr 21#5) = BitVec.ofNat 64 p.hp := by
    rw [hk5.1 21#5 (by decide), hk4.1 21#5 (by decide), hk3.1 21#5 (by decide), d29]
  have htl := hv.tree_le
  rw [esp]
  wp_reframe [DecIn s5.sp, 0x1244682#64 ↦ₛ seed, TypS]
  simp only [sepConj_assoc]
  refine indices s5 seed hseed _ _ p.hp (p.h - p.hp) p.k (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (by omega) (by omega) htl (by omega) (by omega)
    _ _ _ hpc5 hrun5 hal5 hx8 hx9 d11'' hx22 hx25 hx29 ?_
  intro s6 J pc6 run6 al6 sp6 f20  hk6
  have s6eq : InFrame s0 s6 := frame.step (sp6.trans esp.symm)
    (hk6.2.2.trans (hk5.2.2.trans (hk4.2.2.trans (hk3.2.2.trans hk2.2.2))))
  have hI : p.k * 2^p.a ≤ 2^32 := by
    have h2 : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha14
    exact Nat.le_trans (Nat.mul_le_mul hk35 h2) (by decide)
  have hDsplit := pointsToBytes_partition dp D ((p.a * p.k + 7)/8) (by omega)
  simp only [Nat.zero_add] at f20 ⊢
  unfold SignResult
  rw [Vfy16.treeB, Vfy16.leafB, hmd, htb, hlb]
  refine sepWP_of_pre_eq ?_ (ready hdr hmc hs hth hwd hxn hxpk hfpk hfn hgo s0 s6 outp P dp seed sk R
    (D.take ((p.a * p.k + 7)/8)) hseed hsk hR
    (Spec.toInt ((D.drop ((p.a*p.k+7)/8)).take ((p.h-p.hp+7)/8)) % 2^64 % 2^(p.h-p.hp))
    (Spec.toInt ((D.drop ((p.a*p.k+7)/8 + (p.h-p.hp+7)/8)).take ((p.hp+7)/8)) % 2^64 % 2^p.hp)
    p.hp p.d p.m p.h p.a p.k off
    (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) htl))
    (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega)))
    hp1 hp9 (by omega) (by omega) ha1 (by omega) hk1 (by omega) (by rw [List.length_take]; omega)
    (by rw [List.length_take]; omega) hI bound.1 bound.2
    (J ∗ ((dp + BitVec.ofNat 64 ((p.a * p.k + 7)/8)) ↦ₛ D.drop ((p.a * p.k + 7)/8)) ∗
     ((s5.sp + 232#64) ↦₆₄ dp) ∗ ((s5.sp + 240#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗ F)
    R0 pc6 run6 s6eq al6 f20 (by rw [hk6.1 21#5 (by decide),hx29])
    (by rw [hk6.1 24#5 (by decide), hk5.1 24#5 (by decide), hk4.1 24#5 (by decide),
      hk3.1 24#5 (by decide), hk2.1 24#5 (by decide), g24])
    (by rw [hk6.1 25#5 (by decide), hx25])
    (by rw [hk6.1 26#5 (by decide), hk5.1 26#5 (by decide), hk4.1 26#5 (by decide),
      hk3.1 26#5 (by decide), d26])
    (by rw [hk6.1 27#5 (by decide), hk5.1 27#5 (by decide), hk4.1 27#5 (by decide),
      hk3.1 27#5 (by decide), d27, List.length_take, Nat.min_eq_left (by omega)])
    (by rw [hk6.1 28#5 (by decide), hk5.1 28#5 (by decide), hk4.1 28#5 (by decide),
      hk3.1 28#5 (by decide), d28]))
  rw [sp6, hDsplit]
  simp only [DecOut, Flex, Fresh, Spare, At, Tables, HeapAt, Vfy16.PrmR, Xmss16.TreeTyp, BitVec.add_assoc, BitVec.reduceAdd]
  frame_perm

end Harness.Shake.Sign32
