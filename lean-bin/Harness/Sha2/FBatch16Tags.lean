import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16Single
import Harness.Sha2.FBatch16Many
import Harness.Sha2.FBatch16Branch
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

theorem switching (s : State) (d : Info) (a z m : Nat) (hz : z ≤ 7)
    (size : m = 2^z) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hp : s.pc = (if z = 0 then 0x21b278#64 else 0x21b25c#64))
    (hr : s.status = .Running) (ha : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 240#64))
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m)
    (x22 : s.readReg64 (.gpr 22#5) = 3#64)
    (next : ∀ t : State, t.pc = 0x21b290#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 22#5, 23#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 240#64) ↦ₛ rows (stage d 3#32) a m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 240#64) ↦ₛ rows (stage d 6#32) a m) ∗ F) post := by
  subst m
  cases z with
  | zero => exact single s d a F target post hp hr ha x19 x20 x22 next
  | succ z =>
    have pos := Nat.two_pow_pos z
    have lt : 2^z ≤ 64 := Nat.pow_le_pow_right (by decide) (show z ≤ 6 by omega)
    rw [Nat.pow_succ, Nat.mul_comm] at x20 next ⊢
    exact many s d a (2^z) pos lt F target post hp hr ha x19 x20 x22 next

set_option maxHeartbeats 8000000 in
theorem replaceType (s : State) (d : Info) (a z m : Nat) (hz : z ≤ 7)
    (size : m = 2^z) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21b24c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 240#64))
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m)
    (next : ∀ t : State, t.pc = 0x21b290#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 240#64) →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 22#5) = 3#64 →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 96#64) ↦₆₄ d.ap) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗
       ((s.sp + 240#64) ↦ₛ rows (stage d 3#32) a m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 96#64) ↦₆₄ d.ap) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗
       ((s.sp + 240#64) ↦ₛ rows (stage d 6#32) a m) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (branch s d z m hz (((s.sp + 240#64) ↦ₛ rows (stage d 6#32) a m) ∗ F) target post
    hpc hrun hal x19 x20 ?_)
  · frame_perm
  intro u up ur ua us u19 u20 u22 u23 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (switching u d a z m hz size (((s.sp + 96#64) ↦₆₄ d.ap) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗ F) target post
    up ur ua (by rw [us];exact u19) u20 u22 ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us)
    ((ct.1 19#5 (by decide)).trans u19) ((ct.1 20#5 (by decide)).trans u20) ((ct.1 22#5 (by decide)).trans u22) ((ct.1 23#5 (by decide)).trans u23)
    (ct.2.2.trans cu))
  rw [us];frame_perm

end Harness.Sha2.FBatch16
