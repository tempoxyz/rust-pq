import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch24Single
import Harness.Sha2.FBatch24Many
import Harness.Sha2.FBatch24Branch
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

theorem switching (s : State) (d : Info) (a z m : Nat) (hz : z ≤ 7)
    (size : m = 2^z) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hp : s.pc = (if z = 0 then 0x2228c4#64 else 0x2228a8#64))
    (hr : s.status = .Running) (ha : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = (s.sp + 224#64))
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 m)
    (x19 : s.readReg64 (.gpr 19#5) = 3#64)
    (next : ∀ t : State, t.pc = 0x2228dc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 24#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 224#64) ↦ₛ rows (stage d 3#32) a m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 224#64) ↦ₛ rows (stage d 6#32) a m) ∗ F) post := by
  subst m
  cases z with
  | zero => exact single s d a F target post hp hr ha x20 x28 x19 next
  | succ z =>
    have pos := Nat.two_pow_pos z
    have lt : 2^z ≤ 64 := Nat.pow_le_pow_right (by decide) (show z ≤ 6 by omega)
    rw [Nat.pow_succ, Nat.mul_comm] at x28 next ⊢
    exact many s d a (2^z) pos lt F target post hp hr ha x20 x28 x19 next

set_option maxHeartbeats 8000000 in
theorem replaceType (s : State) (d : Info) (a z m : Nat) (hz : z ≤ 7)
    (size : m = 2^z) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222898#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = (s.sp + 224#64))
    (x24 : s.readReg64 (.gpr 24#5) = d.seed)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 m)
    (next : ∀ t : State, t.pc = 0x2228dc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = 3#64 →
      t.readReg64 (.gpr 20#5) = (s.sp + 224#64) →
      t.readReg64 (.gpr 24#5) = d.seed →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 m →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 88#64) ↦₆₄ d.ap) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗
       ((s.sp + 224#64) ↦ₛ rows (stage d 3#32) a m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 88#64) ↦₆₄ d.ap) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗
       ((s.sp + 224#64) ↦ₛ rows (stage d 6#32) a m) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (branch s d z m hz (((s.sp + 224#64) ↦ₛ rows (stage d 6#32) a m) ∗ F) target post
    hpc hrun hal x20 x24 x28 ?_)
  · frame_perm
  intro u up ur ua us u19 u20 u24 u28 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (switching u d a z m hz size (((s.sp + 88#64) ↦₆₄ d.ap) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗ F) target post
    up ur ua (by rw [us];exact u20) u28 u19 ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us)
    ((ct.1 19#5 (by decide)).trans u19) ((ct.1 20#5 (by decide)).trans u20) ((ct.1 24#5 (by decide)).trans u24) ((ct.1 28#5 (by decide)).trans u28)
    (ct.2.2.trans cu))
  rw [us];frame_perm

end Harness.Sha2.FBatch24
