import Harness.Sha2.Sign32Digits
import Harness.Shake.Sign16B2bLib
import Harness.Shake.Sign16B2bTop
import Harness.Perm
import Harness.Sha2.SchedOk
open Harness.Alloc
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Sign16.B2

namespace Harness.Sha2.Sign32

arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem digitHead (s : State) (leaf mask : BitVec 64) (a : Nat) (ha : a < 24)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2236e0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = leaf)
    (x23 : s.readReg64 (.gpr 23#5) = mask)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (next : ∀ t : State, t.pc = 0x22373c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 8#5) = 4#64 →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 ([] : List Nat).length →
      t.readReg64 (.gpr 22#5) = 0#64 →
      t.readReg64 (.gpr 23#5) = 0#64 →
      t.readReg64 (.gpr 24#5) = 0#64 →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (2^a-1) → KeepRegsV [20#5, 21#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ leaf) ∗
       ((s.sp + 32#64) ↦₆₄ mask) ∗
       ((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 32#64) 8 ∗
       memRegion (s.sp + 168#64) 4 ∗ F) post := by
  have hcode := sign32_hasCode
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z168 => ?_
  refine SepWP.exists_elim fun z32 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  wp_sym_steps 12
  rw [Shake.Sign16.mvn_mask a ha]
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · have val : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a)) &&& 31#64) =
        BitVec.ofNat 32 a := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
        show (31%2^64 : Nat) = 2^5-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      omega
    rw [val]
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

theorem base2b (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (md : BitVec 64) (bytes : List (BitVec 8)) (a k off0 : Nat) (ha : a < 24) (ha0 : 0 < a)
    (hbl : bytes.length < 2^32) (hk0 : 0 < k) (hk : k < 2^20)
    (hheap : off0 + 20*k + 20 ≤ 0x1000000) (hL : (a*k+7)/8 ≤ bytes.length)
    (s : State) (leaf mask : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2236e0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = leaf)
    (x23 : s.readReg64 (.gpr 23#5) = mask)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 bytes.length)
    (x29 : s.readReg64 (.gpr 29#5) = md)
    (next : ∀ (t : State) (dp : BitVec 64) (cap g off : Nat),
      VecOk dp k cap off0 g off → t.pc = 0x223864#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 8#5) = dp → KeepRegsV [20#5, 21#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ leaf) ∗
       ((s.sp + 32#64) ↦₆₄ mask) ∗
       ((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       VecMemS s.sp dp (Spec.base2b bytes a k) cap off0 g off ∗
       ((s.sp + 632#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       stackFrameAt s.sp 112 ∗
       (md ↦ₛ bytes) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 32#64) 8 ∗
       memRegion (s.sp + 168#64) 4 ∗
       ((s.sp + 616#64) ↦₆₄ 0#64) ∗
       ((s.sp + 624#64) ↦₆₄ 4#64) ∗
       ((s.sp + 632#64) ↦₆₄ 0#64) ∗
       HeapAt off0 ∗
       stackFrameAt s.sp 112 ∗
       (md ↦ₛ bytes) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (digitHead s leaf mask a ha
    (((s.sp + 616#64) ↦₆₄ 0#64) ∗
       ((s.sp + 624#64) ↦₆₄ 4#64) ∗
       ((s.sp + 632#64) ↦₆₄ 0#64) ∗
       HeapAt off0 ∗
       stackFrameAt s.sp 112 ∗
       (md ↦ₛ bytes) ∗ F) target post hpc hrun hal x19 x23 x27 ?_)
  · frame_perm
  intro u up ur ua us u8 u19 u22 u23 u24 u25 ku
  have hok : VecOk 4#64 ([] : List Nat).length 0 off0 0 off0 := by
    refine ⟨by simp, by simp, by omega, by omega, Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  refine Harness.Sha2.Sched.pre_eq ?_ (gb2b_loop hgo md bytes a k off0 ha ha0 hbl hk hheap hL k [] 0 0 0
    u 4#64 0#64 0 0 off0 (((s.sp + 24#64) ↦₆₄ leaf) ∗
       ((s.sp + 32#64) ↦₆₄ mask) ∗
       ((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗ F) target post (by simp) hk0 hok (by omega)
    (by simp) up ur ua u8 u19 u22 u23 ((ku.1 27#5 (by decide)).trans x27) ((ku.1 28#5 (by decide)).trans x28) ((ku.1 29#5 (by decide)).trans x29)
    u24 u25 ((ku.1 26#5 (by decide)).trans x26) ?_)
  · rw [us]
    simp only [VecMemS, enc, List.flatMap_nil, List.length_nil, Nat.mul_zero, Nat.sub_zero,
      memRegion_zero, pointsToBytes_nil, emp_sepConj]
    ac_rfl
  intro t dp cap g off v tp tr ta ts t8 kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t dp cap g off v tp tr ta (ts.trans us) t8
    (ku.trans (KeepRegsV.mono (by decide) kt.toV)))
  rw [us,List.nil_append,Spec.base2b];frame_perm

end Harness.Sha2.Sign32
