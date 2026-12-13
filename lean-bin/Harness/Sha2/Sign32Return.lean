import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Writes
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.SignRegs
import Harness.Shake.Sign32Epi
import Harness.Shake.Sign16Contract
import Harness.Shake.Xmss16Frame
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)


theorem saved_eq (sp x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64) :
    Saved (sp + 5040#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 =
      (((sp + 4944#64) ↦₆₄ x29) ∗ ((sp + 4952#64) ↦₆₄ x30) ∗ ((sp + 4960#64) ↦₆₄ x28) ∗
       ((sp + 4968#64) ↦₆₄ x27) ∗ ((sp + 4976#64) ↦₆₄ x26) ∗ ((sp + 4984#64) ↦₆₄ x25) ∗
       ((sp + 4992#64) ↦₆₄ x24) ∗ ((sp + 5000#64) ↦₆₄ x23) ∗ ((sp + 5008#64) ↦₆₄ x22) ∗
       ((sp + 5016#64) ↦₆₄ x21) ∗ ((sp + 5024#64) ↦₆₄ x20) ∗ ((sp + 5032#64) ↦₆₄ x19)) := by
  simp only [Saved]
  rw [show sp + 5040#64 - 96#64 = sp + 4944#64 from by bv_omega,
    show sp + 5040#64 - 88#64 = sp + 4952#64 from by bv_omega,
    show sp + 5040#64 - 80#64 = sp + 4960#64 from by bv_omega,
    show sp + 5040#64 - 72#64 = sp + 4968#64 from by bv_omega,
    show sp + 5040#64 - 64#64 = sp + 4976#64 from by bv_omega,
    show sp + 5040#64 - 56#64 = sp + 4984#64 from by bv_omega,
    show sp + 5040#64 - 48#64 = sp + 4992#64 from by bv_omega,
    show sp + 5040#64 - 40#64 = sp + 5000#64 from by bv_omega,
    show sp + 5040#64 - 32#64 = sp + 5008#64 from by bv_omega,
    show sp + 5040#64 - 24#64 = sp + 5016#64 from by bv_omega,
    show sp + 5040#64 - 16#64 = sp + 5024#64 from by bv_omega,
    show sp + 5040#64 - 8#64 = sp + 5032#64 from by bv_omega]

/-- The epilogue: close the 5040-byte frame, restore, return. -/
theorem pepi (s : State) (vD x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22383c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 5040#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → (calleeSavedVRegs s').1 = vD →
      (calleeSavedVRegs s').2 = (calleeSavedVRegs s).2 →
      post s' (Saved (s.sp + 5040#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ ((s.sp + 4928#64) ↦₆₄ vD) ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Saved (s.sp + 5040#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ ((s.sp + 4928#64) ↦₆₄ vD) ∗ F) post := by
  have hcode := sign32_hasCode
  have hS := saved_eq s.sp x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
  rw [hS]
  wp_sym_steps 10
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hS]; try ac_rfl
  all_goals first | (simp [wp_norm, hrun];done) | rfl

theorem finish (s0 s : State) (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22383c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hs : s.sp = s0.sp - 5040#64) (hv : (calleeSavedVRegs s).2 = (calleeSavedVRegs s0).2)
    (next : ∀ t : State, t.pc = s0.readReg64 .lr → t.status = .Running →
      t.sp = s0.sp → CalleeSavedPreserved s0 t →
      post t (Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 112#64) ↦₆₄ BitVec.truncate 64 (s0.readVReg128 8#5)) ∗ F)) :
    SepWP Harness.Text.textProg (s0.readReg64 .lr) s (Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 112#64) ↦₆₄ BitVec.truncate 64 (s0.readVReg128 8#5)) ∗ F) post := by
  have sp : s.sp + 5040#64 = s0.sp := by rw [hs]; bv_omega
  refine Harness.Sha2.Sched.pre_eq ?_ (pepi s (BitVec.truncate 64 (s0.readVReg128 8#5)) (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) F post hpc hrun hal ?_)
  · rw [sp,show s.sp + 4928#64 = s0.sp - 112#64 by rw [hs];bv_omega]
  intro t tp tr ts t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 td tv
  rw [sp] at ts ⊢
  rw [show s.sp + 4928#64 = s0.sp - 112#64 by rw [hs];bv_omega]
  exact next t tp tr ts ⟨t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, Prod.ext td (tv.trans hv)⟩



theorem moveOut (s : State) (out ptr : BitVec 64) (cap a b : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x223824#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 b)
    (next : ∀ t : State, t.pc = 0x22383c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((out ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((out + 8#64) ↦₆₄ ptr) ∗
       ((out + 16#64) ↦₆₄ BitVec.ofNat 64 (a+b)) ∗
       ((s.sp + 48#64) ↦₆₄ out) ∗
       ((s.sp + 616#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 624#64) ↦₆₄ ptr) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 48#64) ↦₆₄ out) ∗
       ((s.sp + 616#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 624#64) ↦₆₄ ptr) ∗
       memRegion out 24 ∗ F) post := by
  have hcode := sign32_hasCode
  rw [memRegion_split' (b := out) (N := 24) (n := 8) (k := 16)
      (b' := (out + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := (out + 8#64)) (N := 16) (n := 8) (k := 8)
      (b' := (out + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z16 => ?_
  refine SepWP.exists_elim fun z8 => ?_
  refine SepWP.exists_elim fun z0 => ?_
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_)
  · rw [BitVec.ofNat_add];frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]

open Harness.Shake.Sign16 (OutSig)

/-- Only the spill word reused by write_all must be exposed to the caller.
Everything else remains in the separating frame, including old vector storage. -/
theorem resultRegion (s0 : State) (out : BitVec 64) (sig : List (BitVec 8))
    (cap off : Nat) (h : 0 < sig.length ∧ sig.length < 65536) (hl : sig.length ≤ cap)
    (hf : off+cap ≤ 0x1000000) (R : SepProp) :
    Shake.Xmss16.Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) ∗
       ((s0.sp - 112#64) ↦₆₄ (BitVec.truncate 64 (s0.readVReg128 8#5))) ∗ (out ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((out + 8#64) ↦₆₄ newPtr1 off) ∗
       ((out + 16#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
       (newPtr1 off ↦ₛ sig) ∗ R ⊢ OutSig out s0.sp sig := by
  unfold OutSig
  refine Entails.sepExists_right (BitVec.ofNat 64 cap) (Entails.sepExists_right (newPtr1 off)
    (Entails.sepExists_right (s0.readReg64 (.gpr 20#5))
    (Entails.sepExists_right (((s0.sp - 96#64) ↦₆₄ (s0.readReg64 (.gpr 29#5))) ∗ ((s0.sp - 88#64) ↦₆₄ (s0.readReg64 (.gpr 30#5))) ∗ ((s0.sp - 80#64) ↦₆₄ (s0.readReg64 (.gpr 28#5))) ∗ ((s0.sp - 72#64) ↦₆₄ (s0.readReg64 (.gpr 27#5))) ∗ ((s0.sp - 64#64) ↦₆₄ (s0.readReg64 (.gpr 26#5))) ∗ ((s0.sp - 56#64) ↦₆₄ (s0.readReg64 (.gpr 25#5))) ∗ ((s0.sp - 48#64) ↦₆₄ (s0.readReg64 (.gpr 24#5))) ∗ ((s0.sp - 40#64) ↦₆₄ (s0.readReg64 (.gpr 23#5))) ∗ ((s0.sp - 32#64) ↦₆₄ (s0.readReg64 (.gpr 22#5))) ∗ ((s0.sp - 24#64) ↦₆₄ (s0.readReg64 (.gpr 21#5))) ∗ ((s0.sp - 8#64) ↦₆₄ (s0.readReg64 (.gpr 19#5))) ∗
       ((s0.sp - 112#64) ↦₆₄ (BitVec.truncate 64 (s0.readVReg128 8#5))) ∗
       R) ?_)))
  refine Entails.pure_right ⟨?_,h.1,h.2,?_⟩ (Entails.of_eq ?_)
  · rw [BitVec.toNat_ofNat];omega
  · simp only [newPtr1,BitVec.toNat_add,BitVec.toNat_ofNat,Arm64.USER_VA_LIMIT];omega
  · rw [Shake.Xmss16.Saved];frame_perm

end Harness.Sha2.Sign32
