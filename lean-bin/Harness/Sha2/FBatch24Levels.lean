import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch24Height
import Harness.Sha2.Fpk24View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg24 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk24 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
theorem advance (s : State) (d : Info) (h m z : Nat) (hu : h < z) (hz : z ≤ 7)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222ee4#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Step s d m m)
    (next : ∀ t : State, t.pc = (if h+1 = z then 0x222ee8#64 else 0x222a1c#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → Height t d m →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 ((h+1)+1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗ F) post := by
  have hcode := fBatch24_hasCode
  obtain ⟨x29, x25, x23, x27, x19, x28, x15⟩ := r
  have eq : BitVec.ofNat 32 z = BitVec.ofNat 32 (h+1) ↔ h+1=z := by
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat];omega
  have inc : BitVec.ofNat 32 (h+1) + 1#32 = BitVec.ofNat 32 (h+1+1) := by rw [BitVec.ofNat_add (h+1)]
  wp_sym_steps 7
  refine C512.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm];try frame_perm
  · simp [wp_norm,Shake.Fpk24.w32_of z (by omega),eq]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> assumption
  · simp [wp_norm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem layer (s : State) (d : Info) (h i z a m : Nat) (hu : h < z) (hz : z ≤ 7) (base : a = i*2^(z-(h+1))) (pos : 0 < m) (hm : m ≤ 64) (lim : a+m < 2^32)
    (hms : MemsetOk) (hmc : MemcpyOk) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222a1c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Height s d (2*m))
    (next : ∀ t : State, t.pc = (if h+1 = z then 0x222ee8#64 else 0x222a1c#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp → Height t d m →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Level s.sp d i z (h+1) ∗
       Tier s.sp d (h+1) a m ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Level s.sp d i z h ∗
       Tier s.sp d h (2*a) (2*m) ∗ F) post := by
  refine C512.pre_eq ?_ (openHeight s d h i z a m hu hz base pos hm lim
    (Spilled s.sp d ∗
       ((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       memRegion (s.sp + 160#64) 64 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 12512#64) 640 ∗
       memRegion (s.sp + 13152#64) 640 ∗
       Tier s.sp d h (2*a) (2*m) ∗ F) target post hpc hrun hal r ?_)
  · rw [Level];frame_perm
  intro u up ur ua us ru cu
  refine C512.pre_eq ?_ (reduceTier u d h a m lim pos hm hms hmc
    (((s.sp + 16#64) ↦₆₄ prefixWord d) ∗
       ((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 32#64) ↦₆₄ BitVec.ofNat 64 z) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (h+1)) ∗ F) target post up ur ua ru ?_)
  · rw [us];frame_perm
  intro v vp vr va vs rv cv
  refine C512.pre_eq ?_ (advance v d h m z hu hz
    (((s.sp + 28#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 16#64) ↦₆₄ prefixWord d) ∗
       ((s.sp + 152#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       ((s.sp + 48#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 128#64) ↦₆₄ secondWord d (BitVec.ofNat 32 (h+1))) ∗
       ((s.sp + 136#64) ↦₆₄ hiHeight (BitVec.ofNat 32 (h+1))) ∗
       memRegion (s.sp + 160#64) 64 ∗
       Spilled s.sp d ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 12512#64) 640 ∗
       memRegion (s.sp + 13152#64) 640 ∗
       Tier s.sp d (h+1) a m ∗ F) target post vp vr va rv ?_)
  · rw [vs,us];frame_perm
  intro t tp tr ta ts rt ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans (vs.trans us)) rt (ct.trans (cv.trans cu)))
  rw [vs,us,Level]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 128#64) (secondWord d (BitVec.ofNat 32 (h+1)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 136#64) (hiHeight (BitVec.ofNat 32 (h+1)))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 144#64) (BitVec.ofNat 64 m)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 152#64) (BitVec.ofNat 32 a)) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem levels (d : Info) (i z : Nat) (f : Fits i z) (hz : z ≤ 7)
    (hms : MemsetOk) (hmc : MemcpyOk) (l : Nat) :
    ∀ (h : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    h+l=z → s.pc = (if h = z then 0x222ee8#64 else 0x222a1c#64) → s.status = .Running → s.spAligned = true →
    Height s d (2^(z-h)) →
    (∀ t : State, t.pc = 0x222ee8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Level s.sp d i z z ∗
       Tier s.sp d z i 1 ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (Level s.sp d i z h ∗
       Tier s.sp d h (i*2^(z-h)) (2^(z-h)) ∗ F) post := by
  induction l with
  | zero =>
    intro h s F target post eq hp hr ha _ next
    rw [Nat.add_zero] at eq
    subst h
    rw [Nat.sub_self,Nat.pow_zero,Nat.mul_one]
    simp only [ite_true] at hp
    exact next s hp hr ha rfl rfl
  | succ l ih =>
    intro h s F target post eq hp hr ha r next
    let m := 2^(z-(h+1))
    let a := i*m
    have hu : h < z := by omega
    have mpos : 0 < m := Nat.two_pow_pos _
    have ms : m ≤ 64 := Nat.pow_le_pow_right (by decide) (show z-(h+1) ≤ 6 by omega)
    have ma : a + m < 2^32 := f.range hu
    have twice : 2^(z-h) = 2*m := by
      rw [show z-h = z-(h+1)+1 by omega,Nat.pow_succ,Nat.mul_comm]
    have dbl : i*2^(z-h) = 2*a := by
      rw [twice,Nat.mul_left_comm]
    rw [ite_eq_right (by omega : h ≠ z)] at hp
    rw [twice] at r
    refine C512.pre_eq ?_ (layer s d h i z a m hu hz rfl mpos ms ma hms hmc F target post hp hr ha r ?_)
    · rw [dbl,twice]
    intro u up ur ua us ru cu
    refine C512.pre_eq ?_ (ih (h+1) u F target post (by omega) up ur ua ru ?_)
    · rw [us]
    · rw [us]
      intro t tp tr ta ts ct
      exact next t tp tr ta ts (ct.trans cu)

end Reduce

end Harness.Sha2.FBatch24
