import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Block
import Harness.Sha2.Kg24Specs
import Harness.Sha2.SkBlocks24Loop
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem serialize (hms : MemsetOk) (hmc : MemcpyOk)
    (layer kp : BitVec 32) (tree : BitVec 64) (sk : List (BitVec 8)) (hsk : sk.length = 24)
    (q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 64)
    (lo6 : BitVec.setWidth 8 q6 = kp.extractLsb' 24 8)
    (lo0 : BitVec.setWidth 8 q0 = kp.extractLsb' 16 8)
    (lo2 : BitVec.setWidth 8 q2 = kp.extractLsb' 8 8)
    (lo4 : BitVec.setWidth 8 q4 = kp.extractLsb' 0 8)
    (r : Nat) : ∀ (i : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    i+r=51 → i<51 →
    s.pc = 0x21c620#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (64*i) →
      s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 i →
      s.readReg64 (.gpr 21#5) = 128#64 →
      s.readReg64 (.gpr 22#5) = 3#64 →
      s.readReg64 (.gpr 25#5) = 5#64 →
      s.readReg64 (.gpr 24#5) = (s.sp + 4976#64) →
      s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 layer →
      s.readReg64 (.gpr 28#5) = rev64 tree →
    (∀ t : State, t.pc = 0x21c6e8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [21#5, 22#5, 24#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4976#64) ↦ₛ skIn layer tree kp sk) ∗
       ((s.sp + 272#64) ↦₆₄ q0) ∗
       ((s.sp + 280#64) ↦₆₄ q1) ∗
       ((s.sp + 288#64) ↦₆₄ q2) ∗
       ((s.sp + 296#64) ↦₆₄ q3) ∗
       ((s.sp + 304#64) ↦₆₄ q4) ∗
       ((s.sp + 312#64) ↦₆₄ q5) ∗
       ((s.sp + 320#64) ↦₆₄ q6) ∗
       ((s.sp + 328#64) ↦₆₄ q7) ∗
       ((s.sp + 392#64) ↦ₛ sk) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 4976#64) ↦ₛ (List.range i).flatMap (skBlk layer tree kp sk)) ∗
       ((s.sp + 4976#64 + BitVec.ofNat 64 (64 * i)) ↦ₛ List.replicate (64 * (51 - i)) 0#8) ∗
       ((s.sp + 272#64) ↦₆₄ q0) ∗
       ((s.sp + 280#64) ↦₆₄ q1) ∗
       ((s.sp + 288#64) ↦₆₄ q2) ∗
       ((s.sp + 296#64) ↦₆₄ q3) ∗
       ((s.sp + 304#64) ↦₆₄ q4) ∗
       ((s.sp + 312#64) ↦₆₄ q5) ∗
       ((s.sp + 320#64) ↦₆₄ q6) ∗
       ((s.sp + 328#64) ↦₆₄ q7) ∗
       ((s.sp + 392#64) ↦ₛ sk) ∗ F) post := by
  induction r with
  | zero => intro i s F target post c hi;omega
  | succ r ih =>
    intro i s F target post c hi hp hr ha x19 x20 x21 x22 x25 x24 x26 x28 next
    have hrest : 64*(51-i) = 64+64*(51-(i+1)) := by omega
    have hadr : ((s.sp + 4976#64) + BitVec.ofNat 64 (64*i)) + BitVec.ofNat 64 64 =
        (s.sp + 4976#64) + BitVec.ofNat 64 (64*(i+1)) := by
      rw [BitVec.add_assoc (s.sp + 4976#64),← BitVec.ofNat_add];congr 2
    rw [hrest,pointsToBytes_replicate_split,hadr]
    refine Harness.Sha2.Sched.pre_eq ?_ (oneBlock hms hmc s layer kp tree sk hsk i hi
      q0 q1 q2 q3 q4 q5 q6 q7 lo6 lo0 lo2 lo4
      (((s.sp + 4976#64) ↦ₛ (List.range i).flatMap (skBlk layer tree kp sk)) ∗ ((s.sp + 4976#64 + BitVec.ofNat 64 (64 * (i+1))) ↦ₛ List.replicate (64 * (51 - (i+1))) 0#8) ∗ F) target post hp hr ha x19 x20 x21 x22 x25 x24 x26 x28 ?_)
    · frame_perm
    intro u up ur ua us u19 u20 ku
    have merge : ((s.sp + 4976#64) ↦ₛ (List.range i).flatMap (skBlk layer tree kp sk)) ∗ (((s.sp + 4976#64) + BitVec.ofNat 64 (64*i)) ↦ₛ skBlk layer tree kp sk i) = ((s.sp + 4976#64) ↦ₛ (List.range (i+1)).flatMap (skBlk layer tree kp sk)) := by
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,pointsToBytes_append,
        SkBlocks24.pre_len _ _ _ _ hsk]
    by_cases e : i+1=51
    · rw [ite_eq_left e] at up
      refine Harness.Sha2.Sched.pre_eq ?_ (next u up ur ua us ku)
      rw [skIn,← e,← merge]
      simp only [Nat.sub_self,Nat.mul_zero,List.replicate_zero,pointsToBytes_nil,emp_sepConj];frame_perm
    · rw [ite_eq_right e] at up
      refine Harness.Sha2.Sched.pre_eq ?_ (ih (i+1) u F target post (by omega) (by omega)
        up ur ua u19 u20 ((ku.1 21#5 (by decide)).trans x21) ((ku.1 22#5 (by decide)).trans x22) ((ku.1 25#5 (by decide)).trans x25) (by rw [us];exact ((ku.1 24#5 (by decide)).trans x24)) ((ku.1 26#5 (by decide)).trans x26) ((ku.1 28#5 (by decide)).trans x28) ?_)
      · rw [us,← merge];frame_perm
      intro t tp tr ta ts kt
      refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) (ku.trans kt))
      rw [us]

end Harness.Sha2.Sign24
