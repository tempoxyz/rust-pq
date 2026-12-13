import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Batch
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxHeartbeats 20000000 in
theorem recycle (sp dp : BitVec 64) (d : Args) :
    memRegion (sp + 48#64) 8 ∗
       ((sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (sp + 64#64) 32 ∗
       ((sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((sp + 112#64) ↦₆₄ (rev64 d.tree >>> 56)) ∗
       ((sp + 120#64) ↦₆₄ (rev64 d.tree >>> 48)) ∗
       ((sp + 128#64) ↦₆₄ (rev64 d.tree >>> 40)) ∗
       memRegion (sp + 136#64) 8 ∗
       ((sp + 144#64) ↦₆₄ (rev64 d.tree >>> 32)) ∗
       ((sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       ((sp + 168#64) ↦₆₄ (rev64 d.tree >>> 24)) ∗
       ((sp + 176#64) ↦₆₄ (rev64 d.tree >>> 16)) ∗
       ((sp + 184#64) ↦₆₄ (rev64 d.tree >>> 8)) ∗
       ((sp + 192#64) ↦₆₄ d.sigp) ∗
       ((sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((sp + 208#64) ↦₆₄ BitVec.ofNat 64 (64*d.k)) ∗
       ((sp + 216#64) ↦₃₂ d.typ) ∗
       memRegion (sp + 220#64) 4 ∗
       ((sp + 224#64) ↦₃₂ d.layer) ∗
       memRegion (sp + 228#64) 4 ∗
       ((sp + 232#64) ↦₆₄ BitVec.ofNat 64 (32*(d.a+1))) ∗
       ((sp + 240#64) ↦₆₄ dp) ⊢
    memRegion (sp + 48#64) 8 ∗
       ((sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (sp + 64#64) 88 ∗
       ((sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       memRegion (sp + 168#64) 24 ∗
       ((sp + 192#64) ↦₆₄ d.sigp) ∗
       ((sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (sp + 208#64) 40 := by
  rw [memRegion_split' (b := (sp + 64#64)) (N := 88) (n := 32) (k := 56)
      (b' := (sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 96#64)) (N := 56) (n := 8) (k := 48)
      (b' := (sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 104#64)) (N := 48) (n := 8) (k := 40)
      (b' := (sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 112#64)) (N := 40) (n := 8) (k := 32)
      (b' := (sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 120#64)) (N := 32) (n := 8) (k := 24)
      (b' := (sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 128#64)) (N := 24) (n := 8) (k := 16)
      (b' := (sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 136#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 168#64)) (N := 24) (n := 8) (k := 16)
      (b' := (sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 176#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 208#64)) (N := 40) (n := 8) (k := 32)
      (b' := (sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 216#64)) (N := 32) (n := 4) (k := 28)
      (b' := (sp + 220#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 220#64)) (N := 28) (n := 4) (k := 24)
      (b' := (sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 224#64)) (N := 24) (n := 4) (k := 20)
      (b' := (sp + 228#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 228#64)) (N := 20) (n := 4) (k := 16)
      (b' := (sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (sp + 232#64)) (N := 16) (n := 8) (k := 8)
      (b' := (sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [sepConj_assoc]
  repeat' first | exact Entails.refl _ | apply sepConj_mono | apply pointsTo64_entails_memRegion | apply pointsTo32_entails_memRegion

set_option maxHeartbeats 24000000 in
theorem makeBatch (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (dp : BitVec 64)
    (g : Good d 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2257ac#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Regs s d 0)
    (next : ∀ t : State, t.pc = 0x2258f0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 64#64) 88 ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       memRegion (s.sp + 168#64) 24 ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 208#64) 40 ∗
       (d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       ((s.sp + 248#64) ↦ₛ batch d d.k) ∗
       ((s.sp + 248#64 + BitVec.ofNat 64 (64*d.k)) ↦ₛ List.replicate (64*(35-d.k)) 0#8) ∗
       ((s.sp + 2488#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2628#64) ↦ₛ enc32 (d.padded 1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 48#64) 8 ∗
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
       ((s.sp + 248#64) ↦ₛ List.replicate 2240 0#8) ∗
       ((s.sp + 2488#64) ↦ₛ List.replicate 140 0#8) ∗
       ((s.sp + 2628#64) ↦ₛ List.replicate 140 0#8) ∗ F) post := by
  have hk := g.km
  have e : ((s.sp + 248#64) ↦ₛ List.replicate 2240 0#8) =
      ((s.sp + 248#64) ↦ₛ List.replicate (64*d.k) 0#8) ∗ ((s.sp + 248#64 + BitVec.ofNat 64 (64*d.k)) ↦ₛ List.replicate (64*(35-d.k)) 0#8) := by
    rw [show 2240 = 64*d.k + 64*(35-d.k) from by omega,pointsToBytes_replicate_split]
  rw [e]
  refine Harness.Sha2.Sched.pre_eq ?_ (prepare s d hmc hms dp g
    (memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 64#64) 32 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 220#64) 4 ∗
       memRegion (s.sp + 228#64) 4 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       ((s.sp + 248#64 + BitVec.ofNat 64 (64*d.k)) ↦ₛ List.replicate (64*(35-d.k)) 0#8) ∗
       F) target post hpc hrun hal r ?_)
  · simp only [Shifts,Stride,IndexMem]
    frame_perm
  intro t tp tr ta ts rt ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts rt ct)
  simp only [Shifts,Stride,IndexMem]
  refine Entails.trans (Entails.of_eq ?_) (Entails.trans
    (sepConj_mono_left (Q := ((d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       ((s.sp + 248#64) ↦ₛ batch d d.k) ∗
       ((s.sp + 248#64 + BitVec.ofNat 64 (64*d.k)) ↦ₛ List.replicate (64*(35-d.k)) 0#8) ∗
       ((s.sp + 2488#64) ↦ₛ enc32 (d.padded 0)) ∗
       ((s.sp + 2628#64) ↦ₛ enc32 (d.padded 1)) ∗
       F)) (recycle s.sp dp d)) (Entails.of_eq ?_))
  · frame_perm
  · ac_rfl

end Harness.Sha2.Fpk32
