import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16Initialize
import Harness.Sha2.HMsg16Iter
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem makeMask (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (vec seedp : BitVec 64) (seed : List (BitVec 8)) (m off : Nat)
    (hs : seed.length = 64) (hm : 8 ≤ m) (hm1 : m ≤ 64) (hf : off+3520 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216230#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = vec)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m)
    (x21 : s.readReg64 (.gpr 21#5) = seedp)
    (x24 : s.readReg64 (.gpr 24#5) = 32#64)
    (next : ∀ (t : State) (dst : BitVec 64) (endOff : Nat), t.pc = 0x216498#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = vec →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 24#5) = dst →
      off ≤ endOff → endOff ≤ off+2560 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 440#64) ↦₆₄ BitVec.ofNat 64 (32*((m+31)/32))) ∗
       ((s.sp + 448#64) ↦₆₄ dst) ∗
       ((s.sp + 456#64) ↦₆₄ BitVec.ofNat 64 (32*((m+31)/32))) ∗
       (dst ↦ₛ stream seed ((m+31)/32)) ∗
       (seedp ↦ₛ seed) ∗
       memRegion (s.sp + 144#64) 24 ∗
       memRegion (s.sp + 176#64) 32 ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
       stackFrameAt s.sp 720 ∗
       HeapAt endOff ∗
       anyHeap ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 440#64) 24 ∗
       memRegion (s.sp + 144#64) 24 ∗
       memRegion (s.sp + 176#64) 32 ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
       stackFrameAt s.sp 720 ∗
       (seedp ↦ₛ seed) ∗
       HeapAt off ∗ F) post := by
  refine startStream s vec seedp seed m hm hm1 _ target post hpc hrun hal x19 x20 x21 x24 ?_
  intro u up ur ua us u19 u20 u21 u22 u23 u24 u25 u27 u28 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (iteration u hms hmc vec seedp 1#64 seed m 0 off hs
    (by decide) hm1 (by omega) F target post up ur ua u19 u20 u21 u22 u23 u24 u25 u27 u28 ?_)
  · rw [us];frame_perm
  intro v d1 b vp vr va vs v19 v20 v21 v22 v23 v24 v25 v27 v28 lo top cv
  have sp := vs.trans us
  by_cases h : 32*(0+1) < m
  · rw [ite_eq_left h] at vp
    refine Harness.Sha2.Sched.pre_eq ?_ (iteration v hms hmc vec seedp d1 seed m 1 b hs
      (by decide) hm1 (by omega) (anyHeap ∗ F) target post vp vr va v19 v20 v21 v22 v23 v24 v25 v27 v28 ?_)
    · rw [vs]
    intro t d2 c tp tr ta ts t19 t20 t21 t22 t23 t24 t25 t27 t28 low high ct
    rw [ite_eq_right (by omega : ¬32*(1+1) < m)] at tp
    refine SepWP.weaken_pre ?_ (next t d2 c tp tr ta (ts.trans sp) t19 t20 t24 (by omega)
      (by omega) (ct.trans (cv.trans cu)))
    rw [sp,show (m+31)/32 = 1+1 by omega]
    refine Mgf.ent2 (A := anyHeap) (B := anyHeap) (by sep_focus) (entails_anyHeap _) ?_
    exact Entails.of_eq (by frame_perm)
  · rw [ite_eq_right h] at vp
    refine Harness.Sha2.Sched.pre_eq ?_ (next v d1 b vp vr va sp v19 v20 v24 lo (by omega) (cv.trans cu))
    rw [us,show (m+31)/32 = 0+1 by omega]

end Harness.Sha2.HMsg16
