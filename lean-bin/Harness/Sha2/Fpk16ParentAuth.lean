import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16ParentConsume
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

set_option maxHeartbeats 30000000 in
theorem authenticate (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (dp : BitVec 64)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216b64#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x216b68#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k → (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion (s.sp + 16#64) 248 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 296#64) 16 ∗
       memRegion (s.sp + 320#64) 2744 ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗
       ((s.sp + 3064#64) ↦ₛ roots d d.k) ∗
       memRegion (s.sp + 3064#64 + BitVec.ofNat 64 (16*d.k)) (560-16*d.k) ∗ F) post) :
    SepWP Harness.Text.textProg target s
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
       ((s.sp + 2924#64) ↦ₛ enc32 (d.padded 1)) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗ F) post := by
  have ha := g.ap
  rw [memRegion_split' (b := (s.sp + 352#64)) (N := 184) (n := 8) (k := 176)
      (b' := (s.sp + 360#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 360#64)) (N := 176) (n := 8) (k := 168)
      (b' := (s.sp + 368#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 368#64)) (N := 168) (n := 8) (k := 160)
      (b' := (s.sp + 376#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 376#64)) (N := 160) (n := 8) (k := 152)
      (b' := (s.sp + 384#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 384#64)) (N := 152) (n := 8) (k := 144)
      (b' := (s.sp + 392#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 392#64)) (N := 144) (n := 8) (k := 136)
      (b' := (s.sp + 400#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 400#64)) (N := 136) (n := 8) (k := 128)
      (b' := (s.sp + 408#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 408#64)) (N := 128) (n := 8) (k := 120)
      (b' := (s.sp + 416#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 416#64)) (N := 120) (n := 4) (k := 116)
      (b' := (s.sp + 420#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 420#64)) (N := 116) (n := 4) (k := 112)
      (b' := (s.sp + 424#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 424#64)) (N := 112) (n := 4) (k := 108)
      (b' := (s.sp + 428#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 428#64)) (N := 108) (n := 4) (k := 104)
      (b' := (s.sp + 432#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 432#64)) (N := 104) (n := 8) (k := 96)
      (b' := (s.sp + 440#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 440#64)) (N := 96) (n := 8) (k := 88)
      (b' := (s.sp + 448#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 448#64)) (N := 88) (n := 8) (k := 80)
      (b' := (s.sp + 456#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 456#64)) (N := 80) (n := 8) (k := 72)
      (b' := (s.sp + 464#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 464#64)) (N := 72) (n := 8) (k := 64)
      (b' := (s.sp + 472#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 472#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 480#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 480#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 488#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 488#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 496#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 496#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 504#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 504#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 512#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 512#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 520#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 520#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 528#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (prime s d g
    ((d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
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
       ((s.sp + 3064#64) ↦ₛ leaves d d.k) ∗
       ((s.sp + 2784#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2924#64) ↦ₛ enc32 (d.padded 1)) ∗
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
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (s.sp + 328#64) 8 ∗
       memRegion (s.sp + 420#64) 4 ∗
       memRegion (s.sp + 428#64) 4 ∗
       memRegion (s.sp + 528#64) 8 ∗
       F) target post hpc hrun hal x20 x26 x28 x29 ?_)
  · frame_perm
  intro u up ur ua us ru ut cv
  refine Harness.Sha2.Sched.pre_eq ?_ (climb d g hms hmc d.a 0 u
    (((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (s.sp + 328#64) 8 ∗
       memRegion (s.sp + 420#64) 4 ∗
       memRegion (s.sp + 428#64) 4 ∗
       memRegion (s.sp + 528#64) 8 ∗
       F) target post (by omega) ?_ ur ua ut ru ?_)
  · rw [us,lanes0,lanes0,show tier d 0 d.k = leaves d d.k from rfl];frame_perm
  · rw [ite_eq_right (by omega : 0 ≠ d.a)];exact up
  intro t tp tr ta ts rt ct
  rw [us] at ts ⊢
  obtain ⟨_,_,_,_,t28,t29,_⟩ := rt
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts t28 t29 ((congrArg Prod.snd ct).trans cv))
  refine Mgf.ent1 (F := F) ?_ (consume s d dp g) (Entails.of_eq ?_) <;> simp only [sepConj_assoc]

end Path

end Harness.Sha2.Fpk16
