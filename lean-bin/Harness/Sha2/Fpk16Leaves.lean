import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Prepare
import Harness.Sha2.Fpk16Gather
import Harness.Sha2.Fpk16Rows
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Release
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

theorem dropBatch (sp : BitVec 64) (d : Args) (g : Good d 16) :
    ((sp + 544#64) ↦ₛ output d) ∗ ((sp + 544#64 + BitVec.ofNat 64 (64*d.k)) ↦ₛ List.replicate (64*(35-d.k)) 0#8) ⊢ memRegion (sp + 544#64) 2240 := by
  have hk := g.km
  refine Entails.trans (sepConj_mono_right
    (pointsToBytes_entails_memRegion _ _)) ?_
  rw [List.length_replicate,show 64*(35-d.k) = 2240-64*d.k by omega]
  exact Buf.release _ _ _ _ (output_length d) (by omega) (by decide)

set_option maxHeartbeats 32000000 in
theorem leavesLoop (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (dp : BitVec 64)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217620#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Regs s d d.k)
    (next : ∀ t : State, t.pc = 0x216b64#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 344#64) ↦₆₄ (d.ctx + 64#64)) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 328#64) 8 ∗
       memRegion (s.sp + 352#64) 184 ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       ((s.sp + 3064#64) ↦ₛ leaves d d.k) ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗
       memRegion (s.sp + 544#64) 2240 ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (d.padded 1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       memRegion (s.sp + 16#64) 248 ∗
       memRegion (s.sp + 280#64) 8 ∗
       (d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 320#64) 8 ∗
       memRegion (s.sp + 328#64) 8 ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 184 ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       memRegion (s.sp + 3064#64) 560 ∗
       ((s.sp + 544#64) ↦ₛ batch d d.k) ∗
       ((s.sp + 544#64 + BitVec.ofNat 64 (64*d.k)) ↦ₛ List.replicate (64*(35-d.k)) 0#8) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (d.padded 1)) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F) post := by
  obtain ⟨x20, x21, x22, x23, x25, x26, x27, x28, x29⟩ := r
  refine Harness.Sha2.Sched.pre_eq ?_ (chain s d hms hmc g
    (((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion (s.sp + 3064#64) 560 ∗
       ((s.sp + 544#64 + BitVec.ofNat 64 (64*d.k)) ↦ₛ List.replicate (64*(35-d.k)) 0#8) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 328#64) 8 ∗
       memRegion (s.sp + 352#64) 184 ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 16#64) 248 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 320#64) 8 ∗
       memRegion (s.sp + 336#64) 8 ∗
       F) target post hpc hrun hal x26 ?_)
  · frame_perm
  intro u up ur ua us u19 u26 u28 cu
  rw [← us] at u19
  refine Harness.Sha2.Sched.pre_eq ?_ (gather u d hms hmc g
    (((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 344#64) ↦₆₄ (d.ctx + 64#64)) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (d.padded 1)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       ((s.sp + 544#64 + BitVec.ofNat 64 (64*d.k)) ↦ₛ List.replicate (64*(35-d.k)) 0#8) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 328#64) 8 ∗
       memRegion (s.sp + 352#64) 184 ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       F) target post up ur ua u19 u26 u28 ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts t20 t26 t28 t29 ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans us) t20 t26 t28 t29 (ct.trans cu))
  rw [us]
  refine Mgf.ent2 (by sep_focus) (dropBatch s.sp d g) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxHeartbeats 22000000 in
theorem buildLeaves (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (dp : BitVec 64)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2174e8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Regs s d 0)
    (next : ∀ t : State, t.pc = 0x216b64#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       TableAt s.sp 34 ∗
       ((s.sp + 344#64) ↦₆₄ (d.ctx + 64#64)) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 328#64) 8 ∗
       memRegion (s.sp + 352#64) 184 ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       ((s.sp + 3064#64) ↦ₛ leaves d d.k) ∗
       memRegion (s.sp + BitVec.ofNat 64 (3064+16*d.k)) (16*(35-d.k)) ∗
       memRegion (s.sp + 544#64) 2240 ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (d.padded 1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       memRegion (s.sp + 16#64) 248 ∗
       memRegion (s.sp + 280#64) 8 ∗
       ((s.sp + 320#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 328#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 336#64) ↦₃₂ (be32 d.kp >>> 24)) ∗
       memRegion (s.sp + 340#64) 4 ∗
       ((s.sp + 344#64) ↦₃₂ (be32 d.kp >>> 16)) ∗
       memRegion (s.sp + 348#64) 4 ∗
       ((s.sp + 352#64) ↦₃₂ (be32 d.kp >>> 8)) ∗
       memRegion (s.sp + 356#64) 4 ∗
       ((s.sp + 360#64) ↦₆₄ (rev64 d.tree >>> 56)) ∗
       ((s.sp + 368#64) ↦₆₄ (rev64 d.tree >>> 48)) ∗
       memRegion (s.sp + 376#64) 8 ∗
       ((s.sp + 384#64) ↦₆₄ (rev64 d.tree >>> 40)) ∗
       memRegion (s.sp + 392#64) 8 ∗
       ((s.sp + 400#64) ↦₆₄ (rev64 d.tree >>> 32)) ∗
       memRegion (s.sp + 408#64) 8 ∗
       ((s.sp + 416#64) ↦₆₄ (rev64 d.tree >>> 24)) ∗
       ((s.sp + 424#64) ↦₆₄ (rev64 d.tree >>> 16)) ∗
       ((s.sp + 432#64) ↦₆₄ (rev64 d.tree >>> 8)) ∗
       memRegion (s.sp + 440#64) 8 ∗
       ((s.sp + 448#64) ↦₆₄ rev64 d.tree) ∗
       memRegion (s.sp + 456#64) 8 ∗
       ((s.sp + 464#64) ↦₃₂ d.typ) ∗
       memRegion (s.sp + 468#64) 12 ∗
       ((s.sp + 480#64) ↦₃₂ d.layer) ∗
       memRegion (s.sp + 484#64) 12 ∗
       ((s.sp + 496#64) ↦₆₄ BitVec.ofNat 64 (16*(d.a+1))) ∗
       memRegion (s.sp + 504#64) 8 ∗
       ((s.sp + 512#64) ↦₆₄ dp) ∗
       memRegion (s.sp + 520#64) 16 ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 3064#64) 560 ∗
       ((s.sp + 544#64) ↦ₛ List.replicate 2240 0#8) ∗
       ((s.sp + 2784#64) ↦ₛ List.replicate 140 0#8) ∗
       ((s.sp + 2924#64) ↦ₛ List.replicate 140 0#8) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (makeBatch s d hms hmc dp g (((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       memRegion (s.sp + 16#64) 248 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 3064#64) 560 ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       F)
    target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (leavesLoop u d hms hmc dp g F target post up ur ua ru ?_)
  · rw [us];frame_perm
  · rw [us]
    intro t tp tr ta ts t20 t26 t28 t29 ct
    exact next t tp tr ta ts t20 t26 t28 t29 (ct.trans cu)

end Harness.Sha2.Fpk16
