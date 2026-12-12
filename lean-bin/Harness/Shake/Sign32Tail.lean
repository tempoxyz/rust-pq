/- Assemble R, the FORS signature and the hypertree signature, then restore the caller. -/
import Harness.Shake.Sign32Epi
import Harness.Shake.Sign16Layer
import Harness.Perm
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc

namespace Harness.Shake.Sign32

arm64_proof_prelude

open Harness.Shake.Sign16 (VJ)

theorem e320 (sp : BitVec 64) : sp + 344#64 + 8#64 = sp + 352#64 := by
  rw [BitVec.add_assoc]; rfl

/-! ## Rearrangements (abstract) -/

/-- The precondition, the Vec's pointer cell first for the bridge. -/
theorem tl0 (vcap vptr hsb hsr x328 r208 c656 c664 c672 heap fsb x40 sav o0 o1 o2 sf F : SepProp) :
    ((vcap ∗ vptr ∗ hsb ∗ hsr) ∗ x328 ∗ r208 ∗ c656 ∗ c664 ∗ c672 ∗ heap ∗ fsb ∗ x40 ∗ sav ∗
      o0 ∗ o1 ∗ o2 ∗ sf ∗ F) =
    (vptr ∗ (c656 ∗ c664 ∗ c672 ∗ r208 ∗ heap ∗ sf ∗
      (vcap ∗ hsb ∗ hsr ∗ x328 ∗ fsb ∗ x40 ∗ sav ∗ o0 ∗ o1 ∗ o2 ∗ F))) := by
  ac_rfl

/-- After the bridge, into epiA. -/
theorem tl1 (vptr c656 c664 c672 r208 heap sf vcap X : SepProp) :
    (vptr ∗ (c656 ∗ c664 ∗ c672 ∗ r208 ∗ heap ∗ sf ∗ (vcap ∗ X))) =
    (c656 ∗ c664 ∗ c672 ∗ r208 ∗ heap ∗ sf ∗ (vcap ∗ vptr ∗ X)) := by
  ac_rfl

/-- epiA's result into epiB. -/
theorem tlB (c656 c664 c672 rb r208 heap sf vcap vptr hsb hsr x328 fsb x40 sav o0 o1 o2 F : SepProp) :
    (c656 ∗ c664 ∗ c672 ∗ rb ∗ r208 ∗ heap ∗ sf ∗
      (vcap ∗ vptr ∗ hsb ∗ hsr ∗ x328 ∗ fsb ∗ x40 ∗ sav ∗ o0 ∗ o1 ∗ o2 ∗ F)) =
    (c656 ∗ c664 ∗ c672 ∗ rb ∗ heap ∗ fsb ∗ sf ∗
      (r208 ∗ vcap ∗ vptr ∗ hsb ∗ hsr ∗ x328 ∗ x40 ∗ sav ∗ o0 ∗ o1 ∗ o2 ∗ F)) := by
  ac_rfl

/-- epiB's result into epiC. -/
theorem tlC (c656 c664 c672 db sp0 rb heap fsb sf r208 vcap vptr hsb hsr x328 x40 sav o0 o1 o2
    F : SepProp) :
    (c656 ∗ c664 ∗ c672 ∗ db ∗ sp0 ∗ rb ∗ heap ∗ fsb ∗ sf ∗
      (r208 ∗ vcap ∗ vptr ∗ hsb ∗ hsr ∗ x328 ∗ x40 ∗ sav ∗ o0 ∗ o1 ∗ o2 ∗ F)) =
    (c656 ∗ c664 ∗ c672 ∗ db ∗ sp0 ∗ heap ∗ hsb ∗ x40 ∗ sf ∗
      (rb ∗ fsb ∗ r208 ∗ vcap ∗ vptr ∗ hsr ∗ x328 ∗ sav ∗ o0 ∗ o1 ∗ o2 ∗ F)) := by
  ac_rfl

/-- epiC's result into epiD. -/
theorem tlD (c656 c664 c672 db spare p2 heap hsb x40 sf rb fsb r208 vcap vptr hsr x328 sav o0 o1
    o2 F : SepProp) :
    (c656 ∗ c664 ∗ c672 ∗ db ∗ spare ∗ p2 ∗ heap ∗ hsb ∗ x40 ∗ sf ∗
      (rb ∗ fsb ∗ r208 ∗ vcap ∗ vptr ∗ hsr ∗ x328 ∗ sav ∗ o0 ∗ o1 ∗ o2 ∗ F)) =
    (sav ∗ c656 ∗ c664 ∗ o0 ∗ o1 ∗ o2 ∗
      (db ∗ spare ∗ heap ∗ fsb ∗ r208 ∗ (vcap ∗ vptr ∗ hsb ∗ hsr) ∗ x328 ∗ x40 ∗ sf ∗
        (c672 ∗ p2 ∗ rb ∗ F))) := by
  ac_rfl

/-! ## The bridge at 0x2304c0 -/

/-- What the bridge keeps. -/
theorem liftLength (vptr a b c d e f g h i j k l m r o p len F : SepProp) :
    (vptr ∗ (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ (g ∗ h ∗ i ∗ j ∗ k ∗ l ∗ m ∗ r ∗ o ∗ p ∗ (len ∗ F)))) =
    (vptr ∗ len ∗ (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ (g ∗ h ∗ i ∗ j ∗ k ∗ l ∗ m ∗ r ∗ o ∗ p ∗ F))) := by
  frame_perm

abbrev KB : List (BitVec 5) := [19#5, 20#5, 21#5, 23#5, 24#5, 25#5, 27#5, 28#5]

set_option maxHeartbeats 8000000 in
/-- 0x2304c0: load x26 and x22 (the hypertree signature's pointer), then b 0x22fc7c. -/
theorem tbridge (s : State) (ptrJ len : BitVec 64) (G : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2304c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22fc7c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 26#5) = ptrJ → s'.readReg64 (.gpr 22#5) = len → KeepRegs KB s s' →
      SepWP Harness.Text.textProg target s' (((s.sp + 352#64) ↦₆₄ ptrJ) ∗ ((s.sp + 48#64) ↦₆₄ len) ∗ G) post) :
    SepWP Harness.Text.textProg target s (((s.sp + 352#64) ↦₆₄ ptrJ) ∗ ((s.sp + 48#64) ↦₆₄ len) ∗ G) post := by
  have hcode := sign32_hasCode
  wp_sym_steps 3
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rfl
  · refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
    simp only [KB, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]

/-! ## The tail: 0x2304c0 to ret -/

set_option maxHeartbeats 80000000 in
/-- 0x2304c0 to ret: the hypertree signature's pointer reloaded from its Vec, then the epilogue
assembles R ‖ SIG_FORS ‖ SIG_HT in a fresh Vec, moves it to the return slot and restores the
twelve saved registers. -/
theorem sign32_tail (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s : State) (R fs hs : List (BitVec 8)) (hR : R.length = 32)
    (hfs : 32 ≤ fs.length) (hfs' : fs.length < 2 ^ 23) (hhs : 0 < hs.length)
    (hhs' : hs.length < 2 ^ 23) (capJ : Nat) (ptrJ fp outp z0 z1 z2 o0 o1 o2 lenc : BitVec 64)
    (off0 : Nat) (hoff : off0 + 3 * fs.length + hs.length + 136 ≤ 0x1000000)
    (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2304c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx22 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs.length)
    (hx24 : s.readReg64 (.gpr 24#5) = fp)
    (hfin : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 1056#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Xmss16.Saved (s.sp + 1056#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        ((s.sp + 720#64) ↦₆₄
          BitVec.ofNat 64 (rnc1 (R ++ fs).length hs.length (R ++ fs).length)) ∗
        ((s.sp + 728#64) ↦₆₄ newPtr1 (off0 + 64 + fs.length)) ∗
        (outp ↦₆₄ BitVec.ofNat 64 (rnc1 (R ++ fs).length hs.length (R ++ fs).length)) ∗
        ((outp + 8#64) ↦₆₄ newPtr1 (off0 + 64 + fs.length)) ∗
        ((outp + 16#64) ↦₆₄ BitVec.ofNat 64 ((R ++ fs).length + hs.length)) ∗
        ((newPtr1 (off0 + 64 + fs.length) ↦ₛ ((R ++ fs) ++ hs)) ∗
         memRegion (newPtr1 (off0 + 64 + fs.length) +
             BitVec.ofNat 64 ((R ++ fs).length + hs.length))
           (rnc1 (R ++ fs).length hs.length (R ++ fs).length - ((R ++ fs).length + hs.length)) ∗
         HeapAt (off0 + 64 + fs.length + rnc1 (R ++ fs).length hs.length (R ++ fs).length) ∗
         (fp ↦ₛ fs) ∗ ((s.sp + 192#64) ↦ₛ R) ∗ VJ (s.sp + 344#64) capJ ptrJ hs ∗
         ((s.sp + 360#64) ↦₆₄ lenc) ∗ ((s.sp + 56#64) ↦₆₄ outp) ∗ stackFrameAt s.sp 112 ∗
         (((s.sp + 736#64) ↦₆₄ BitVec.ofNat 64 (R ++ fs).length) ∗
          (newPtr1 (off0 + 32) ↦ₛ (R ++ fs)) ∗ (newPtr1 off0 ↦ₛ R) ∗ (((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 hs.length) ∗ F))))) :
    SepWP Harness.Text.textProg x30 s
      (VJ (s.sp + 344#64) capJ ptrJ hs ∗ ((s.sp + 360#64) ↦₆₄ lenc) ∗ ((s.sp + 192#64) ↦ₛ R) ∗
       ((s.sp + 720#64) ↦₆₄ z0) ∗ ((s.sp + 728#64) ↦₆₄ z1) ∗ ((s.sp + 736#64) ↦₆₄ z2) ∗
       HeapAt off0 ∗ (fp ↦ₛ fs) ∗ ((s.sp + 56#64) ↦₆₄ outp) ∗
       Xmss16.Saved (s.sp + 1056#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
       (outp ↦₆₄ o0) ∗ ((outp + 8#64) ↦₆₄ o1) ∗ ((outp + 16#64) ↦₆₄ o2) ∗
       stackFrameAt s.sp 112 ∗ (((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 hs.length) ∗ F)) post := by
  have hDl : (R ++ fs).length = 32 + fs.length := by rw [List.length_append, hR]
  simp only [VJ, e320]
  rw [tl0, liftLength]
  refine tbridge s ptrJ (BitVec.ofNat 64 hs.length) _ x30 post hpc hrun hal ?_
  intro s1 hpc1 hrun1 hal1 hsp1 h25 h26 k1
  rw [← liftLength, tl1]
  refine sepWP_of_pre_eq ?_ (epiA hdr hmc s1 R hR z0 z1 z2 off0 (by omega) ?FA x30 post hpc1 hrun1
    hal1 ?_)
  · rw [hsp1]
  intro sA hpcA hrunA halA hspA hA19 hA20 hA21 hA8 kA
  refine sepWP_of_pre_eq ?_ (epiB hdr hmc sA R fs hR hfs (by omega) fp off0 (by omega) ?FB x30
    post hpcA hrunA halA hA19 hA20 hA21 hA8
    (by rw [kA.1 23#5 (by decide), k1.1 23#5 (by decide), hx22])
    (by rw [kA.1 24#5 (by decide), k1.1 24#5 (by decide), hx24]) ?_)
  · rw [hspA, hsp1]
    exact (tlB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  intro sB hpcB hrunB halB hspB hB19 hB20 hB21 hB22 kB
  refine sepWP_of_pre_eq ?_ (epiC hdr hmc sB (R ++ fs) hs (by rw [hDl]; omega) hhs (by omega)
    (newPtr1 (off0 + 32)) ptrJ (off0 + 64 + fs.length) (by rw [hDl]; omega) ?FC x30 post
    hpcB hrunB halB hB19 hB20 (by rw [hB21, hDl])
    (by rw [hB22, hDl, Nat.add_sub_cancel_left]) (by rw [hDl]; omega)
    (by rw [kB.1 26#5 (by decide), kA.1 26#5 (by decide), h25])
    (by rw [kB.1 22#5 (by decide), kA.1 22#5 (by decide), h26])
    outp ?_)
  · rw [hspB, hspA, hsp1, hDl]
    exact (tlC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  intro sC hpcC hrunC halC hspC hC19 hC20 hC26 hC21 kC
  refine sepWP_of_pre_eq ?_ (epiD sC outp
    (BitVec.ofNat 64 (rnc1 (R ++ fs).length hs.length (R ++ fs).length))
    (newPtr1 (off0 + 64 + fs.length)) o0 o1 o2 (R ++ fs).length hs.length
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ?FD post hpcC hrunC halC hC20 hC21 hC26 ?_)
  · rw [hspC, hspB, hspA, hsp1]
    exact (tlD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  intro sD hpcD hrunD hspD hD19 hD20 hD21 hD22 hD23 hD24 hD25 hD26 hD27 hD28 hD29 hvD
  rw [hspC, hspB, hspA, hsp1]
  simpa only [VJ, e320] using hfin sD hpcD hrunD (by rw [hspD, hspC, hspB, hspA, hsp1]) hD19 hD20
    hD21 hD22 hD23 hD24 hD25 hD26 hD27 hD28 hD29
    (hvD.trans (kC.2.2.trans (kB.2.2.trans (kA.2.2.trans k1.2.2))))



end Harness.Shake.Sign32
