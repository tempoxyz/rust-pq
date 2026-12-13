import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Spill
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk32Wide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.Forest Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem spill (s : State) (d : Args)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x225050#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x2250e8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Height t d 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       Adr d ∗
       (d.ctx ↦ₛ enc64 (seedSt512 d.pk)) ∗
       ((s.sp + 48#64) ↦₆₄ prefixWord d) ∗
       ((s.sp + 64#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 72#64) ↦₆₄ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 80#64) ↦₆₄ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 88#64) ↦₆₄ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 96#64) ↦₆₄ (iv d).2.2.2.2.1) ∗
       ((s.sp + 112#64) ↦₆₄ (iv d).2.2.2.1) ∗
       ((s.sp + 120#64) ↦₆₄ (iv d).2.2.1) ∗
       ((s.sp + 128#64) ↦₆₄ (iv d).2.1) ∗
       ((s.sp + 144#64) ↦₆₄ (iv d).1) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       Adr d ∗
       (d.ctx ↦ₛ enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗ F) post := by
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z144 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  refine SepWP.exists_elim fun z120 => ?_
  refine SepWP.exists_elim fun z112 => ?_
  refine SepWP.exists_elim fun z96 => ?_
  refine SepWP.exists_elim fun z88 => ?_
  refine SepWP.exists_elim fun z80 => ?_
  refine SepWP.exists_elim fun z72 => ?_
  refine SepWP.exists_elim fun z64 => ?_
  refine SepWP.exists_elim fun z48 => ?_
  refine spillWords s d z48 z64 z72 z80 z88 z96 z112 z120 z128 z144 F target post hpc hrun hal x28 ?_
  intro t tp tr ta ts rt ct v0 v1 h0 h1
  subst v0 v1
  exact next t tp tr ta ts rt ct

set_option maxHeartbeats 16000000 in
theorem gate (s : State) (d : Args)
    (g : Good d 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224e8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x225050#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗ F) post := by
  have hcode := fpk32_hasCode
  have h := g.ap
  have a := g.am
  have k := g.kp
  have u := g.km
  have an : BitVec.ofNat 32 d.a ≠ 0#32 := by
    intro e;have := congrArg BitVec.toNat e;simp only [BitVec.toNat_ofNat] at this;omega
  wp_sym_steps 1
  simp only [Shake.Fpk24.w32_of d.a (by omega)]
  wp_sym_steps 2
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm,Shake.Fpk24.w64_of32 d.k (by omega)]
    intro e;have := congrArg BitVec.toNat e;simp only [BitVec.toNat_ofNat] at this;omega
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm,x28]
  · simp [wp_norm]

set_option maxHeartbeats 24000000 in
theorem ascend (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk)
    (g : Good d 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224e8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x224e90#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       Adr d ∗
       (d.ctx ↦ₛ enc64 (seedSt512 d.pk)) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 640 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗
       row s.sp d d.a 0 d.k ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       Adr d ∗
       (d.ctx ↦ₛ enc64 (seedSt512 d.pk)) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 640 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗
       row s.sp d 0 0 d.k ∗ F) post := by
  refine C512.pre_eq ?_ (gate s d g (((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       Adr d ∗
       (d.ctx ↦ₛ enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 640 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       row s.sp d 0 0 d.k ∗
       F)
    target post hpc hrun hal x25 x28 ?_)
  · frame_perm
  intro u up ur ua us u28 cu
  refine C512.pre_eq ?_ (spill u d (((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 3888#64) 640 ∗
       memRegion (s.sp + 4528#64) 640 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       row s.sp d 0 0 d.k ∗
       F)
    target post up ur ua u28 ?_)
  · rw [us]; frame_perm
  intro v vp vr va vs rv cv
  refine C512.pre_eq ?_ (levels d hms hmc g d.a 0 v (((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       Adr d ∗
       (d.ctx ↦ₛ enc64 (seedSt512 d.pk)) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       F)
    target post (by omega) ?_ vr va rv ?_)
  · rw [vs,us,PathFixed,Spilled];frame_perm
  · rw [ite_eq_right (by have := g.ap;omega : 0 ≠ d.a)]
    exact vp
  intro t tp tr ta ts t28 ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans (vs.trans us)) t28 (ct.trans (cv.trans cu)))
  rw [vs,us,PathFixed,Spilled]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 48#64) (prefixWord d)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 64#64) (firstWord d)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 72#64) ((iv d).2.2.2.2.2.2.2)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 80#64) ((iv d).2.2.2.2.2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 88#64) ((iv d).2.2.2.2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 96#64) ((iv d).2.2.2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 112#64) ((iv d).2.2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 120#64) ((iv d).2.2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 128#64) ((iv d).2.1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 144#64) ((iv d).1)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Fpk32
