import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16Reserve
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem hashBlock (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (seedp : BitVec 64) (seed : List (BitVec 8)) (i off : Nat)
    (hs : seed.length = 64) (hi0 : i ≤ 1) (hf : off+2240 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216398#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = seedp)
    (x22 : s.readReg64 (.gpr 22#5) = 64#64)
    (x28 : s.readReg64 (.gpr 28#5) = 1#64)
    (x25 : s.readReg64 (.gpr 25#5) = 0x200290#64)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 i)
    (next : ∀ (t : State) (hi : Nat), t.pc = 0x216420#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →

      off ≤ hi → hi ≤ off+1216 → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 144#64) 24 ∗
       ((s.sp + 176#64) ↦ₛ Spec.sha256 (seed ++ Spec.toByte i 4)) ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
       stackFrameAt s.sp 720 ∗
       (seedp ↦ₛ seed) ∗
       HeapAt hi ∗
       anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 144#64) 24 ∗
       memRegion (s.sp + 176#64) 32 ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
       stackFrameAt s.sp 720 ∗
       (seedp ↦ₛ seed) ∗
       HeapAt off ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (reserveCtr s hmc seedp seed off hs (by omega)
    (memRegion (s.sp + 176#64) 32 ∗
     SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
     stackFrameAt (s.sp - 112#64) 608 ∗
     F)
    target post hpc hrun hal x21 x22 x28 ?_)
  · rw [show stackFrameAt s.sp 720 = _ from stackFrameAt_split s.sp 112 608];frame_perm
  intro u up ur ua us u26 u1 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (counter hms hmc u (newPtr1 (off+64)) seed i (off+192)
    (memRegion (s.sp + 144#64) 24 ∗
     (seedp ↦ₛ seed) ∗
     anyHeap ∗
     F) target post up ur ua u26 (by rw [hs];exact u1)
    ((ku.1 25#5 (by decide)).trans x25) ((ku.1 27#5 (by decide)).trans x27) (by omega) (by omega) (by omega) ?_)
  · rw [hs,us,show stackFrameAt s.sp 720 = _ from stackFrameAt_split s.sp 112 608];frame_perm
  intro t hi tp tr ta ts kt lo top
  refine SepWP.weaken_pre ?_ (next t hi tp tr ta (ts.trans us) (by omega) (by omega) (ku.trans kt))
  rw [us]
  refine Mgf.ent2 (A := anyHeap) (B := anyHeap) (by sep_focus) (entails_anyHeap _) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.HMsg16
