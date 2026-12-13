import Harness.Sha2.FBatch16Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg16Ref
import Harness.Sha2.Chunks
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Keep
import Harness.Perm
import Harness.Sha2.FBatch16ParentGather
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Node
import Harness.Shake.Fpk24Body
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.ThashVals16Neon
import Harness.Shake.Fpk24Tree
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch16
open KeccakBin KeccakBin.Round Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

namespace Reduce

set_option maxHeartbeats 20000000 in
theorem runLayer (s : State) (d : Info) (h a m z : Nat) (xs ys : List (BitVec 32)) (hx : xs.length = 128) (hy : ys.length = 128)
    (hh : h < 7) (pos : 0 < m) (hm : m ≤ 64) (lim : a+m < 2^32) (hms : MemsetOk) (hmc : MemcpyOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bb8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Inner s a m 0)
    (next : ∀ t : State, t.pc = 0x21bd24#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 8432#64) →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 m →
      t.readReg64 (.gpr 22#5) = 3#64 →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 z →
      t.readReg64 (.gpr 26#5) = (s.sp + 8944#64) →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (h+1) →
      t.readReg64 (.gpr 29#5) = 176#64 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Pad s.sp d h ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗
       ((s.sp + 40#64) ↦₆₄ d.seed) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       Tier s.sp d (h+1) a m ∗
       ((s.sp + 8432#64) ↦ₛ enc32 (patched xs a 0 m)) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 (patched ys a 1 m)) ∗
       memRegion (s.sp + 240#64) 8192 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Pad s.sp d h ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗
       ((s.sp + 40#64) ↦₆₄ d.seed) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       Tier s.sp d h (2*a) (2*m) ∗
       ((s.sp + 8432#64) ↦ₛ enc32 xs) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 ys) ∗
       memRegion (s.sp + 240#64) 8192 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (buildRows s d h a m xs ys hx hy pos hm lim hmc
    (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗ ((s.sp + 40#64) ↦₆₄ d.seed) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗ ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F)
    target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (compress u d h a m xs ys hx hy hm lim hms hmc
    (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 52#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗
       Tier s.sp d h (2*a) (2*m) ∗
       Pad s.sp d h ∗
       memRegion (s.sp + 240#64 + BitVec.ofNat 64 (64*m)) (64*(128-m)) ∗ F)
    target post up ur ua ru ?_)
  · rw [us];frame_perm
  intro v vp vr va vs v19 v21 v22 v26 v29 cv
  refine Harness.Sha2.Sched.pre_eq ?_ (harvest v d h a m z hh pos hm hmc
    (Pad s.sp d h ∗
       ((s.sp + 40#64) ↦₆₄ d.seed) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       ((s.sp + 8432#64) ↦ₛ enc32 (patched xs a 0 m)) ∗
       ((s.sp + 8944#64) ↦ₛ enc32 (patched ys a 1 m)) ∗
       memRegion (s.sp + 240#64 + BitVec.ofNat 64 (64*m)) (64*(128-m)) ∗ F) target post vp vr va (by rw [vs];exact v19) v21 v22 (by rw [vs];exact v26) v29 ?_)
  · rw [vs,us];frame_perm
  intro t tp tr ta ts t19 t21 t22 t23 t26 t27 t29 ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans (vs.trans us))
    (by rw [← us,← vs];exact t19) t21 t22 t23 (by rw [← us,← vs];exact t26) t27 t29 (ct.trans (cv.trans cu)))
  rw [vs,us]
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length
    (a := (s.sp + 240#64)) (lengthRows (reduced d h) _ (reducedLen _ _) a m)) ?_
  rw [memRegion_split' (b := (s.sp + 240#64)) (N := 8192) (n := 64*m) (k := 64*(128-m))
    (b' := (s.sp + 240#64 + BitVec.ofNat 64 (64*m))) (by omega) rfl (by decide)]
  exact Entails.of_eq (by frame_perm)

end Reduce

end Harness.Sha2.FBatch16
