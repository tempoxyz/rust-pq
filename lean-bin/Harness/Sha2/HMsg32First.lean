import Harness.Sha2.HMsg32Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg32Frame
import Harness.Sha2.HMsg32Join
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem toSeed (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (vec pr ps pk pm : BitVec 64) (m : Nat)
    (r seed root msg : List (BitVec 8)) (off : Nat)
    (hr : r.length = 32) (hs : seed.length = 32) (hk : root.length = 32)
    (hp : 0 < msg.length) (hhi : msg.length < 2^32) (hf : off+4200 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2241a0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = vec)
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 m)
    (x2 : s.readReg64 (.gpr 2#5) = pr)
    (x3 : s.readReg64 (.gpr 3#5) = ps)
    (x4 : s.readReg64 (.gpr 4#5) = pk)
    (x5 : s.readReg64 (.gpr 5#5) = pm)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 msg.length)
    (next : ∀ (t : State) (hi : Nat), t.pc = 0x2243f8#64 → t.status = .Running → t.spAligned = true → t.sp = (s.sp - 400#64) →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 20#5) = vec →
      t.readReg64 (.gpr 21#5) = (newPtr1 hi) →
      t.readReg64 (.gpr 24#5) = 64#64 →
      off+96 ≤ hi → hi ≤ off+2144 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Park s ∗
       memRegion ((s.sp - 400#64) + 24#64) 24 ∗
       memRegion (s.sp - 400#64) 16 ∗
       memRegion ((s.sp - 400#64) + 16#64) 8 ∗
       memRegion ((s.sp - 400#64) + 112#64) 192 ∗
       memRegion ((s.sp - 400#64) + 48#64) 64 ∗
       stackFrameAt (s.sp - 400#64) 1648 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ((newPtr1 hi) ↦ₛ (r ++ seed ++ Spec.sha512 (r ++ seed ++ root ++ msg))) ∗
       memRegion (newPtr1 off) (hi-off) ∗
       HeapAt (hi+128) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (stackFrameAt s.sp 2048 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       HeapAt off ∗ F) post := by
  rw [space]
  refine Harness.Sha2.Sched.pre_eq ?_ (enter s vec pr ps pk pm m msg.length
    (memRegion (s.sp - 400#64) 16 ∗
       memRegion ((s.sp - 400#64) + 16#64) 8 ∗
       memRegion ((s.sp - 400#64) + 112#64) 192 ∗
       memRegion ((s.sp - 400#64) + 48#64) 64 ∗
       stackFrameAt (s.sp - 400#64) 1648 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       HeapAt off ∗
     F) target post hpc hrun hal x0 x1 x2 x3 x4 x5 x6 ?_)
  · frame_perm
  intro u up ur ua us ul u0 u1 u2 u3 u4 u27 u26 u25 u22 u23 u19 u20 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (makeSeed u hms hmc vec pr ps pk pm m r seed root msg off
    hr hs hk hp hhi hf (Park s ∗
     memRegion (s.sp - 400#64) 16 ∗
     F)
    target post up ur ua ul (by rw [us,u0]) u1 u2 u3 u4 u27 u26 u25 u22 u23 u19 u20 ?_)
  · rw [us];frame_perm
  intro t hi tp tr ta ts t19 t20 t21 t24 a b ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t hi tp tr ta (ts.trans us)
    t19 t20 t21 t24 a b (ct.trans cu))
  rw [us];frame_perm

end Harness.Sha2.HMsg32
