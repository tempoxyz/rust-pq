import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch32Single
import Harness.Sha2.FBatch32Many
import Harness.Sha2.FBatch32Branch
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

theorem switching (s : State) (d : Info) (a z m : Nat) (hz : z ≤ 7)
    (size : m = 2^z) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hp : s.pc = (if z = 0 then 0x228f40#64 else 0x228f24#64))
    (hr : s.status = .Running) (ha : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 256#64))
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m)
    (x25 : s.readReg64 (.gpr 25#5) = 3#64)
    (next : ∀ t : State, t.pc = 0x228f58#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 21#5, 22#5, 25#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 256#64) ↦ₛ rows (stage d 3#32) a m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 256#64) ↦ₛ rows (stage d 6#32) a m) ∗ F) post := by
  subst m
  cases z with
  | zero => exact single s d a F target post hp hr ha x19 x21 x25 next
  | succ z =>
    have pos := Nat.two_pow_pos z
    have lt : 2^z ≤ 64 := Nat.pow_le_pow_right (by decide) (show z ≤ 6 by omega)
    rw [Nat.pow_succ, Nat.mul_comm] at x21 next ⊢
    exact many s d a (2^z) pos lt F target post hp hr ha x19 x21 x25 next

set_option maxHeartbeats 8000000 in
theorem replaceType (s : State) (d : Info) (a z m : Nat) (hz : z ≤ 7)
    (size : m = 2^z) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228f14#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 256#64))
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m)
    (x22 : s.readReg64 (.gpr 22#5) = d.seed)
    (next : ∀ t : State, t.pc = 0x228f58#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 256#64) →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 22#5) = d.seed →
      t.readReg64 (.gpr 25#5) = 3#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗
       ((s.sp + 256#64) ↦ₛ rows (stage d 3#32) a m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗
       ((s.sp + 256#64) ↦ₛ rows (stage d 6#32) a m) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (branch s d z m hz (((s.sp + 256#64) ↦ₛ rows (stage d 6#32) a m) ∗ F) target post
    hpc hrun hal x19 x21 x22 ?_)
  · frame_perm
  intro u up ur ua us u19 u21 u22 u25 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (switching u d a z m hz size (((s.sp + 120#64) ↦₆₄ d.ap) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((d.ap + 12#64) ↦₃₂ 3#32) ∗ F) target post
    up ur ua (by rw [us];exact u19) u21 u25 ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us)
    ((ct.1 19#5 (by decide)).trans u19) ((ct.1 21#5 (by decide)).trans u21) ((ct.1 22#5 (by decide)).trans u22) ((ct.1 25#5 (by decide)).trans u25)
    (ct.2.2.trans cu))
  rw [us];frame_perm

end Harness.Sha2.FBatch32
