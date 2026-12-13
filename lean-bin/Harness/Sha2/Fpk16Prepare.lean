import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Batch
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxHeartbeats 20000000 in
theorem recycle (sp dp : BitVec 64) (d : Args) :
    ((sp + 320#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((sp + 328#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((sp + 336#64) ↦₃₂ (be32 d.kp >>> 24)) ∗
       memRegion (sp + 340#64) 4 ∗
       ((sp + 344#64) ↦₃₂ (be32 d.kp >>> 16)) ∗
       memRegion (sp + 348#64) 4 ∗
       ((sp + 352#64) ↦₃₂ (be32 d.kp >>> 8)) ∗
       memRegion (sp + 356#64) 4 ∗
       ((sp + 360#64) ↦₆₄ (rev64 d.tree >>> 56)) ∗
       ((sp + 368#64) ↦₆₄ (rev64 d.tree >>> 48)) ∗
       memRegion (sp + 376#64) 8 ∗
       ((sp + 384#64) ↦₆₄ (rev64 d.tree >>> 40)) ∗
       memRegion (sp + 392#64) 8 ∗
       ((sp + 400#64) ↦₆₄ (rev64 d.tree >>> 32)) ∗
       memRegion (sp + 408#64) 8 ∗
       ((sp + 416#64) ↦₆₄ (rev64 d.tree >>> 24)) ∗
       ((sp + 424#64) ↦₆₄ (rev64 d.tree >>> 16)) ∗
       ((sp + 432#64) ↦₆₄ (rev64 d.tree >>> 8)) ∗
       memRegion (sp + 440#64) 8 ∗
       ((sp + 448#64) ↦₆₄ rev64 d.tree) ∗
       memRegion (sp + 456#64) 8 ∗
       ((sp + 464#64) ↦₃₂ d.typ) ∗
       memRegion (sp + 468#64) 12 ∗
       ((sp + 480#64) ↦₃₂ d.layer) ∗
       memRegion (sp + 484#64) 12 ∗
       ((sp + 496#64) ↦₆₄ BitVec.ofNat 64 (16*(d.a+1))) ∗
       memRegion (sp + 504#64) 8 ∗
       ((sp + 512#64) ↦₆₄ dp) ∗
       memRegion (sp + 520#64) 16 ∗
       ((sp + 536#64) ↦₆₄ d.sigp) ⊢
    memRegion (sp + 320#64) 8 ∗
       memRegion (sp + 328#64) 8 ∗
       memRegion (sp + 336#64) 8 ∗
       memRegion (sp + 344#64) 8 ∗
       memRegion (sp + 352#64) 184 ∗
       ((sp + 536#64) ↦₆₄ d.sigp) := by
  rw [memRegion_split' (b := (sp + 336#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 340#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 344#64)) (N := 8) (n := 4) (k := 4)
      (b' := (sp + 348#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 352#64)) (N := 184) (n := 4) (k := 180)
      (b' := (sp + 356#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 356#64)) (N := 180) (n := 4) (k := 176)
      (b' := (sp + 360#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 360#64)) (N := 176) (n := 8) (k := 168)
      (b' := (sp + 368#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 368#64)) (N := 168) (n := 8) (k := 160)
      (b' := (sp + 376#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 376#64)) (N := 160) (n := 8) (k := 152)
      (b' := (sp + 384#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 384#64)) (N := 152) (n := 8) (k := 144)
      (b' := (sp + 392#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 392#64)) (N := 144) (n := 8) (k := 136)
      (b' := (sp + 400#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 400#64)) (N := 136) (n := 8) (k := 128)
      (b' := (sp + 408#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 408#64)) (N := 128) (n := 8) (k := 120)
      (b' := (sp + 416#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 416#64)) (N := 120) (n := 8) (k := 112)
      (b' := (sp + 424#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 424#64)) (N := 112) (n := 8) (k := 104)
      (b' := (sp + 432#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 432#64)) (N := 104) (n := 8) (k := 96)
      (b' := (sp + 440#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 440#64)) (N := 96) (n := 8) (k := 88)
      (b' := (sp + 448#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 448#64)) (N := 88) (n := 8) (k := 80)
      (b' := (sp + 456#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 456#64)) (N := 80) (n := 8) (k := 72)
      (b' := (sp + 464#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 464#64)) (N := 72) (n := 4) (k := 68)
      (b' := (sp + 468#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 468#64)) (N := 68) (n := 12) (k := 56)
      (b' := (sp + 480#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 480#64)) (N := 56) (n := 4) (k := 52)
      (b' := (sp + 484#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 484#64)) (N := 52) (n := 12) (k := 40)
      (b' := (sp + 496#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 496#64)) (N := 40) (n := 8) (k := 32)
      (b' := (sp + 504#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 504#64)) (N := 32) (n := 8) (k := 24)
      (b' := (sp + 512#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 512#64)) (N := 24) (n := 8) (k := 16)
      (b' := (sp + 520#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [sepConj_assoc]
  repeat' first | exact Entails.refl _ | apply sepConj_mono | apply pointsTo64_entails_memRegion | apply pointsTo32_entails_memRegion

set_option maxHeartbeats 24000000 in
theorem makeBatch (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (dp : BitVec 64)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2174e8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Regs s d 0)
    (next : ∀ t : State, t.pc = 0x217620#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 320#64) 8 ∗
       memRegion (s.sp + 328#64) 8 ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 184 ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 544#64) ↦ₛ batch d d.k) ∗
       ((s.sp + 544#64 + BitVec.ofNat 64 (64*d.k)) ↦ₛ List.replicate (64*(35-d.k)) 0#8) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (d.padded 1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 320#64) ↦₆₄ 0xfffffff800000000#64) ∗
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
       ((s.sp + 544#64) ↦ₛ List.replicate 2240 0#8) ∗
       ((s.sp + 2784#64) ↦ₛ List.replicate 140 0#8) ∗
       ((s.sp + 2924#64) ↦ₛ List.replicate 140 0#8) ∗ F) post := by
  have hk := g.km
  have e : ((s.sp + 544#64) ↦ₛ List.replicate 2240 0#8) =
      ((s.sp + 544#64) ↦ₛ List.replicate (64*d.k) 0#8) ∗ ((s.sp + 544#64 + BitVec.ofNat 64 (64*d.k)) ↦ₛ List.replicate (64*(35-d.k)) 0#8) := by
    rw [show 2240 = 64*d.k + 64*(35-d.k) from by omega,pointsToBytes_replicate_split]
  rw [e]
  refine Harness.Sha2.Sched.pre_eq ?_ (prepare s d hmc hms dp g
    (memRegion (s.sp + 340#64) 4 ∗
       memRegion (s.sp + 348#64) 4 ∗
       memRegion (s.sp + 356#64) 4 ∗
       memRegion (s.sp + 376#64) 8 ∗
       memRegion (s.sp + 392#64) 8 ∗
       memRegion (s.sp + 408#64) 8 ∗
       memRegion (s.sp + 440#64) 8 ∗
       memRegion (s.sp + 456#64) 8 ∗
       memRegion (s.sp + 468#64) 12 ∗
       memRegion (s.sp + 484#64) 12 ∗
       memRegion (s.sp + 504#64) 8 ∗
       memRegion (s.sp + 520#64) 16 ∗
       ((s.sp + 544#64 + BitVec.ofNat 64 (64*d.k)) ↦ₛ List.replicate (64*(35-d.k)) 0#8) ∗
       F) target post hpc hrun hal r ?_)
  · simp only [Shifts,Stride,IndexMem]
    frame_perm
  intro t tp tr ta ts rt ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts rt ct)
  simp only [Shifts,Stride,IndexMem]
  refine Entails.trans (Entails.of_eq ?_) (Entails.trans
    (sepConj_mono_left (Q := ((d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 544#64) ↦ₛ batch d d.k) ∗
       ((s.sp + 544#64 + BitVec.ofNat 64 (64*d.k)) ↦ₛ List.replicate (64*(35-d.k)) 0#8) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (d.padded 1)) ∗
       F)) (recycle s.sp dp d)) (Entails.of_eq ?_))
  · frame_perm
  · ac_rfl

end Harness.Sha2.Fpk16
