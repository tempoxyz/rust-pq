import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentLoop
import Harness.Sha2.Fpk16ParentFinish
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

set_option maxHeartbeats 32000000 in
theorem level (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (j : Nat)
    (g : Good d 16) (hj : j < d.a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216d84#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (tree : BitVec.truncate 64 (s.readVReg128 8#5) = rev64 d.tree) (r : Header s d j)
    (next : ∀ t : State, t.pc = (if j+1 = d.a then 0x216b68#64 else 0x216d84#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Header t d (j+1) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 368#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 8 16))) ∗
       ((s.sp + 376#64) ↦₆₄ 0#64) ∗
       ((s.sp + 384#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 16 16))) ∗
       ((s.sp + 392#64) ↦₆₄ 0#64) ∗
       ((s.sp + 400#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 24 16))) ∗
       ((s.sp + 408#64) ↦₆₄ 0#64) ∗
       ((s.sp + 416#64) ↦₃₂ d.typ) ∗
       ((s.sp + 424#64) ↦₃₂ d.layer) ∗
       ((s.sp + 432#64) ↦₆₄ (((be32 d.kp).extractLsb' 24 16) ++ ((be32 d.kp).extractLsb' 16 16) ++ ((be32 d.kp).extractLsb' 8 16) ++ ((be32 d.kp).extractLsb' 0 16))) ∗
       ((s.sp + 440#64) ↦₆₄ 0#64) ∗
       ((s.sp + 512#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 520#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       memRegion (s.sp + 448#64) 8 ∗
       memRegion (s.sp + 456#64) 8 ∗
       memRegion (s.sp + 464#64) 8 ∗
       memRegion (s.sp + 472#64) 8 ∗
       memRegion (s.sp + 480#64) 8 ∗
       memRegion (s.sp + 488#64) 8 ∗
       memRegion (s.sp + 496#64) 8 ∗
       memRegion (s.sp + 504#64) 8 ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 344#64) ↦₆₄ (d.ctx + 64#64)) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       memRegion (s.sp + 544#64) 2240 ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗
       ((s.sp + 3064#64) ↦ₛ tier d (j+1) d.k) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (lanes d (j+1) 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (lanes d (j+1) 1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 368#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 8 16))) ∗
       ((s.sp + 376#64) ↦₆₄ 0#64) ∗
       ((s.sp + 384#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 16 16))) ∗
       ((s.sp + 392#64) ↦₆₄ 0#64) ∗
       ((s.sp + 400#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 24 16))) ∗
       ((s.sp + 408#64) ↦₆₄ 0#64) ∗
       ((s.sp + 416#64) ↦₃₂ d.typ) ∗
       ((s.sp + 424#64) ↦₃₂ d.layer) ∗
       ((s.sp + 432#64) ↦₆₄ (((be32 d.kp).extractLsb' 24 16) ++ ((be32 d.kp).extractLsb' 16 16) ++ ((be32 d.kp).extractLsb' 8 16) ++ ((be32 d.kp).extractLsb' 0 16))) ∗
       ((s.sp + 440#64) ↦₆₄ 0#64) ∗
       ((s.sp + 512#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 520#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       memRegion (s.sp + 448#64) 8 ∗
       memRegion (s.sp + 456#64) 8 ∗
       memRegion (s.sp + 464#64) 8 ∗
       memRegion (s.sp + 472#64) 8 ∗
       memRegion (s.sp + 480#64) 8 ∗
       memRegion (s.sp + 488#64) 8 ∗
       memRegion (s.sp + 496#64) 8 ∗
       memRegion (s.sp + 504#64) 8 ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 344#64) ↦₆₄ (d.ctx + 64#64)) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       memRegion (s.sp + 544#64) 2240 ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗
       ((s.sp + 3064#64) ↦ₛ tier d j d.k) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (lanes d j 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (lanes d j 1)) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (openLevel s d j g
    ((d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 344#64) ↦₆₄ (d.ctx + 64#64)) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       memRegion (s.sp + 544#64) 2240 ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗
       ((s.sp + 3064#64) ↦ₛ tier d j d.k) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (lanes d j 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (lanes d j 1)) ∗
       (((s.sp + 368#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 8 16))) ∗
       ((s.sp + 376#64) ↦₆₄ 0#64) ∗
       ((s.sp + 384#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 16 16))) ∗
       ((s.sp + 392#64) ↦₆₄ 0#64) ∗
       ((s.sp + 400#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 24 16))) ∗
       ((s.sp + 408#64) ↦₆₄ 0#64) ∗
       ((s.sp + 432#64) ↦₆₄ (((be32 d.kp).extractLsb' 24 16) ++ ((be32 d.kp).extractLsb' 16 16) ++ ((be32 d.kp).extractLsb' 8 16) ++ ((be32 d.kp).extractLsb' 0 16))) ∗
       ((s.sp + 440#64) ↦₆₄ 0#64) ∗
       ((s.sp + 416#64) ↦₃₂ d.typ) ∗
       ((s.sp + 424#64) ↦₃₂ d.layer)) ∗
       F) target post hpc hrun hal r ?_)
  · simp only [sepConj_assoc];frame_perm
  intro u up ur ua us ru cu
  have tu := (Chain16.d8_keep cu).trans tree
  refine Harness.Sha2.Sched.pre_eq ?_ (prepareAll u d hmc j g hj
    (((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 352#64) ↦₆₄ BitVec.ofNat 64 (31+16*j)) ∗
       ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 (j+1)) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 344#64) ↦₆₄ (d.ctx + 64#64)) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       F) target post up ur ua tu ru ?_)
  · rw [us];simp only [Pad,sepConj_assoc];frame_perm
  intro v vp vr va vs rv cv
  rw [us] at vs ⊢
  obtain ⟨v19,v20,v21,v23,v24,v25,v27,v29⟩ := rv
  refine Harness.Sha2.Sched.pre_eq ?_ (runBatch v d hms hmc j g hj
    (Pad s.sp d j ∗
       (d.sigp ↦ₛ d.sig) ∗
       F) target post vp vr va v21 v24 v25 v27 ?_)
  · rw [vs];frame_perm
  intro t tp tr ta ts rt ct
  rw [vs] at ts ⊢
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts rt (ct.trans (cv.trans cu)))
  unfold Pad
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 352#64) (BitVec.ofNat 64 (31+16*j))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 360#64) (BitVec.ofNat 64 (j+1))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 448#64) (BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 8 16)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 456#64) (0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 464#64) (BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 16 16)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 472#64) (0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 480#64) (BitVec.setWidth 64 (((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 24 16)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 488#64) (0#64)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 496#64) ((((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 24 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 16 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 8 16) ++ ((be32 (BitVec.ofNat 32 (j+1))).extractLsb' 0 16)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 504#64) (0#64)) ?_
  exact Entails.of_eq (by frame_perm)

/-- Authentication paths are independent within a level. At the next
header all k nodes and both SHA-256 counter arrays have advanced once. -/
theorem climb (d : Args) (g : Good d 16) (hms : MemsetOk) (hmc : MemcpyOk) (left : Nat) :
    ∀ (j : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    j + left = d.a → s.pc = (if j = d.a then 0x216b68#64 else 0x216d84#64) →
    s.status = .Running → s.spAligned = true → BitVec.truncate 64 (s.readVReg128 8#5) = rev64 d.tree → Header s d j →
    (∀ t : State, t.pc = 0x216b68#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Header t d d.a → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 368#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 8 16))) ∗
       ((s.sp + 376#64) ↦₆₄ 0#64) ∗
       ((s.sp + 384#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 16 16))) ∗
       ((s.sp + 392#64) ↦₆₄ 0#64) ∗
       ((s.sp + 400#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 24 16))) ∗
       ((s.sp + 408#64) ↦₆₄ 0#64) ∗
       ((s.sp + 416#64) ↦₃₂ d.typ) ∗
       ((s.sp + 424#64) ↦₃₂ d.layer) ∗
       ((s.sp + 432#64) ↦₆₄ (((be32 d.kp).extractLsb' 24 16) ++ ((be32 d.kp).extractLsb' 16 16) ++ ((be32 d.kp).extractLsb' 8 16) ++ ((be32 d.kp).extractLsb' 0 16))) ∗
       ((s.sp + 440#64) ↦₆₄ 0#64) ∗
       ((s.sp + 512#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 520#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       memRegion (s.sp + 448#64) 8 ∗
       memRegion (s.sp + 456#64) 8 ∗
       memRegion (s.sp + 464#64) 8 ∗
       memRegion (s.sp + 472#64) 8 ∗
       memRegion (s.sp + 480#64) 8 ∗
       memRegion (s.sp + 488#64) 8 ∗
       memRegion (s.sp + 496#64) 8 ∗
       memRegion (s.sp + 504#64) 8 ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 344#64) ↦₆₄ (d.ctx + 64#64)) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       memRegion (s.sp + 544#64) 2240 ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗
       ((s.sp + 3064#64) ↦ₛ tier d d.a d.k) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (lanes d d.a 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (lanes d d.a 1)) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 368#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 8 16))) ∗
       ((s.sp + 376#64) ↦₆₄ 0#64) ∗
       ((s.sp + 384#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 16 16))) ∗
       ((s.sp + 392#64) ↦₆₄ 0#64) ∗
       ((s.sp + 400#64) ↦₆₄ BitVec.setWidth 64 (((be32 d.kp).extractLsb' 24 16))) ∗
       ((s.sp + 408#64) ↦₆₄ 0#64) ∗
       ((s.sp + 416#64) ↦₃₂ d.typ) ∗
       ((s.sp + 424#64) ↦₃₂ d.layer) ∗
       ((s.sp + 432#64) ↦₆₄ (((be32 d.kp).extractLsb' 24 16) ++ ((be32 d.kp).extractLsb' 16 16) ++ ((be32 d.kp).extractLsb' 8 16) ++ ((be32 d.kp).extractLsb' 0 16))) ∗
       ((s.sp + 440#64) ↦₆₄ 0#64) ∗
       ((s.sp + 512#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 520#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       memRegion (s.sp + 448#64) 8 ∗
       memRegion (s.sp + 456#64) 8 ∗
       memRegion (s.sp + 464#64) 8 ∗
       memRegion (s.sp + 472#64) 8 ∗
       memRegion (s.sp + 480#64) 8 ∗
       memRegion (s.sp + 488#64) 8 ∗
       memRegion (s.sp + 496#64) 8 ∗
       memRegion (s.sp + 504#64) 8 ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 344#64) ↦₆₄ (d.ctx + 64#64)) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       memRegion (s.sp + 544#64) 2240 ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗
       ((s.sp + 3064#64) ↦ₛ tier d j d.k) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (lanes d j 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (lanes d j 1)) ∗ F) post := by
  induction left with
  | zero =>
    intro j s F target post h hl hr ha _ r next
    rw [Nat.add_zero] at h
    subst j
    simp only [ite_true] at hl
    exact next s hl hr ha rfl r rfl
  | succ left ih =>
    intro j s F target post h hl hr ha tree r next
    have hj : j < d.a := by omega
    rw [ite_eq_right (by omega : j ≠ d.a)] at hl
    refine level s d hms hmc j g hj F target post hl hr ha tree r ?_
    intro t tp tr ta ts rt ct
    have tv := (Chain16.d8_keep ct).trans tree
    refine Harness.Sha2.Sched.pre_eq ?_ (ih (j+1) t F target post (by omega) tp tr ta tv rt ?_)
    · rw [ts]
    · rw [ts]
      intro u up ur ua us ru cu
      exact next u up ur ua us ru (cu.trans ct)

end Path

end Harness.Sha2.Fpk16
