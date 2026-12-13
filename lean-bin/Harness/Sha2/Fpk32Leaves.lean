import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Prepare
import Harness.Sha2.Fpk32Gather
import Harness.Sha2.Fpk32Rows
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Release
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

theorem dropBatch (sp : BitVec 64) (d : Args) (g : Good d 32) :
    ((sp + 248#64) ↦ₛ output d) ∗ ((sp + 248#64 + BitVec.ofNat 64 (64*d.k)) ↦ₛ List.replicate (64*(35-d.k)) 0#8) ⊢ memRegion (sp + 248#64) 2240 := by
  have hk := g.km
  refine Entails.trans (sepConj_mono_right
    (pointsToBytes_entails_memRegion _ _)) ?_
  rw [List.length_replicate,show 64*(35-d.k) = 2240-64*d.k by omega]
  exact Buf.release _ _ _ _ (output_length d) (by omega) (by decide)

set_option maxHeartbeats 32000000 in
theorem leavesLoop (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (dp : BitVec 64)
    (g : Good d 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2258f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Regs s d d.k)
    (next : ∀ t : State, t.pc = 0x224e8c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 64#64) 88 ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       memRegion (s.sp + 168#64) 24 ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 208#64) 40 ∗
       ((d.ctx + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       ((s.sp + 2768#64) ↦ₛ leaves d d.k) ∗
       memRegion (s.sp + BitVec.ofNat 64 (2768+32*d.k)) (32*(35-d.k)) ∗
       memRegion (s.sp + 248#64) 2240 ∗
       ((s.sp + 2488#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2628#64) ↦ₛ enc32 (d.padded 1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 64#64) 88 ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       memRegion (s.sp + 168#64) 24 ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 208#64) 40 ∗
       memRegion (s.sp + 2768#64) 1120 ∗
       ((s.sp + 248#64) ↦ₛ batch d d.k) ∗
       ((s.sp + 248#64 + BitVec.ofNat 64 (64*d.k)) ↦ₛ List.replicate (64*(35-d.k)) 0#8) ∗
       ((s.sp + 2488#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2628#64) ↦ₛ enc32 (d.padded 1)) ∗
       ((d.ctx + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post := by
  obtain ⟨x19, x20, x21, x22, x23, x24, x25, x26, x27⟩ := r
  refine Harness.Sha2.Sched.pre_eq ?_ (chain s d hms hmc g
    (((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion (s.sp + 2768#64) 1120 ∗
       ((s.sp + 248#64 + BitVec.ofNat 64 (64*d.k)) ↦ₛ List.replicate (64*(35-d.k)) 0#8) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 64#64) 88 ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       memRegion (s.sp + 168#64) 24 ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 208#64) 40 ∗
       F) target post hpc hrun hal x25 ?_)
  · frame_perm
  intro u up ur ua us u20 u25 u28 cu
  rw [← us] at u20
  refine Harness.Sha2.Sched.pre_eq ?_ (gather u d hms hmc g
    (((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((d.ctx + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       ((s.sp + 2488#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2628#64) ↦ₛ enc32 (d.padded 1)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       ((s.sp + 248#64 + BitVec.ofNat 64 (64*d.k)) ↦ₛ List.replicate (64*(35-d.k)) 0#8) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 64#64) 88 ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       memRegion (s.sp + 168#64) 24 ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 208#64) 40 ∗
       F) target post up ur ua u20 u25 u28 ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts t25 t28 ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans us) t25 t28 (ct.trans cu))
  rw [us]
  refine Mgf.ent2 (by sep_focus) (dropBatch s.sp d g) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxHeartbeats 22000000 in
theorem buildLeaves (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (dp : BitVec 64)
    (g : Good d 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2257ac#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Regs s d 0)
    (next : ∀ t : State, t.pc = 0x224e8c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 64#64) 88 ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       memRegion (s.sp + 168#64) 24 ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 208#64) 40 ∗
       ((d.ctx + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       ((s.sp + 2768#64) ↦ₛ leaves d d.k) ∗
       memRegion (s.sp + BitVec.ofNat 64 (2768+32*d.k)) (32*(35-d.k)) ∗
       memRegion (s.sp + 248#64) 2240 ∗
       ((s.sp + 2488#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2628#64) ↦ₛ enc32 (d.padded 1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 64#64) 32 ∗
       ((s.sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 112#64) ↦₆₄ (rev64 d.tree >>> 56)) ∗
       ((s.sp + 120#64) ↦₆₄ (rev64 d.tree >>> 48)) ∗
       ((s.sp + 128#64) ↦₆₄ (rev64 d.tree >>> 40)) ∗
       memRegion (s.sp + 136#64) 8 ∗
       ((s.sp + 144#64) ↦₆₄ (rev64 d.tree >>> 32)) ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       ((s.sp + 168#64) ↦₆₄ (rev64 d.tree >>> 24)) ∗
       ((s.sp + 176#64) ↦₆₄ (rev64 d.tree >>> 16)) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 d.tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 (64*d.k)) ∗
       ((s.sp + 216#64) ↦₃₂ d.typ) ∗
       memRegion (s.sp + 220#64) 4 ∗
       ((s.sp + 224#64) ↦₃₂ d.layer) ∗
       memRegion (s.sp + 228#64) 4 ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 (32*(d.a+1))) ∗
       ((s.sp + 240#64) ↦₆₄ dp) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (s.sp + 2768#64) 1120 ∗
       ((s.sp + 248#64) ↦ₛ List.replicate 2240 0#8) ∗
       ((s.sp + 2488#64) ↦ₛ List.replicate 140 0#8) ∗
       ((s.sp + 2628#64) ↦ₛ List.replicate 140 0#8) ∗
       ((d.ctx + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (makeBatch s d hms hmc dp g (((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion (s.sp + 2768#64) 1120 ∗
       ((d.ctx + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       F)
    target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (leavesLoop u d hms hmc dp g F target post up ur ua ru ?_)
  · rw [us];frame_perm
  · rw [us]
    intro t tp tr ta ts t25 t28 ct
    exact next t tp tr ta ts t25 t28 (ct.trans cu)

end Harness.Sha2.Fpk32
