import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentLatch
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


namespace Path

set_option maxHeartbeats 16000000 in
theorem runBatch (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (j : Nat)
    (g : Good d 16) (hj : j < d.a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216f30#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = (s.sp + 2784#64))
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16*(d.a+1)))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (64*d.k))
    (x27 : s.readReg64 (.gpr 27#5) = (s.sp + 544#64))
    (next : ∀ t : State, t.pc = (if j+1 = d.a then 0x216b68#64 else 0x216d84#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Header t d (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (lanes d (j+1) 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (lanes d (j+1) 1)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 344#64) ↦₆₄ (d.ctx + 64#64)) ∗
       memRegion (s.sp + 544#64) 2240 ∗
       ((s.sp + 3064#64) ↦ₛ tier d (j+1) d.k) ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (lanes d (j+1) 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (lanes d (j+1) 1)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       TableAt s.sp 34 ∗
       memRegion (s.sp + 3064#64) 560 ∗
       ((s.sp + 544#64) ↦ₛ stripe d j d.k) ∗
       ((s.sp + 344#64) ↦₆₄ (d.ctx + 64#64)) ∗
       memRegion (s.sp + 544#64 + BitVec.ofNat 64 (64*d.k)) (2240-64*d.k) ∗ F) post := by
  have hk := g.km
  refine Harness.Sha2.Sched.pre_eq ?_ (compress s d hms hmc j g hj (memRegion (s.sp + 544#64 + BitVec.ofNat 64 (64*d.k)) (2240-64*d.k) ∗
       F)
    target post hpc hrun hal x21 x24 x25 x27 ?_)
  · try ac_rfl
  intro u up ur ua us u21 u24 u25 u27 u28 cu
  rw [← us] at u21 u27
  refine Harness.Sha2.Sched.pre_eq ?_ (gatherCore u d hmc j g hj
    (((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (lanes d (j+1) 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (lanes d (j+1) 1)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       ((s.sp + 344#64) ↦₆₄ (d.ctx + 64#64)) ∗
       memRegion (s.sp + 544#64 + BitVec.ofNat 64 (64*d.k)) (2240-64*d.k) ∗
       F) target post up ur ua u21 u24 u25 u27 u28 ?_)
  · rw [us];frame_perm
  intro v vp vr va vs rv cv
  rw [us] at vs ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (rejoin v d j g hj
    (((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (lanes d (j+1) 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (lanes d (j+1) 1)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       ((s.sp + 344#64) ↦₆₄ (d.ctx + 64#64)) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 3064#64) ↦ₛ tier d (j+1) d.k) ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗
       ((s.sp + 544#64) ↦ₛ processed d j) ∗
       memRegion (s.sp + 544#64 + BitVec.ofNat 64 (64*d.k)) (2240-64*d.k) ∗
       F)
    target post vp vr va rv ?_)
  · rw [vs];frame_perm
  intro t tp tr ta ts rt ct
  rw [vs] at ts ⊢
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts rt (ct.trans (cv.trans cu)))
  refine Mgf.ent2 (by sep_focus) (Buf.release (s.sp+544#64) (processed d j) (64*d.k)
    2240 (procLen g hj) (by omega) (by decide)) ?_
  exact Entails.of_eq (by frame_perm)

end Path

end Harness.Sha2.Fpk16
