import Harness.Sha2.Xmss32Calls
import Harness.Sha2.Xmss16Node
import Harness.Alloc.FinishGrowOk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xmss32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

def below : Nat → Nat
  | 0 => wotsFrame
  | k+1 => xFrame k

set_option maxRecDepth 30000

theorem split (sp : BitVec 64) (k : Nat) (hk : k < 32) :
    stackFrameAt sp (xFrame k) =
      memRegion ((sp - 304#64) + 224#64) 80 ∗
      stackFrameAt (sp - 304#64) (below k) ∗ memRegion (sp - 304#64) 224 := by
  have e : xFrame k = 304 + below k := by
    cases k <;> simp only [below,xFrame] <;> omega
  rw [e, stackFrameAt_split sp 304 (below k) (by rw [← e]; simp only [xFrame,wotsFrame,skbFrame]; omega),
    stackFrameAt_eq_memRegion sp 304 (by decide)]
  change memRegion (sp - 304#64) 304 ∗ _ = _
  rw [memRegion_split' (b := (sp - 304#64)) (N := 304) (n := 224) (k := 80) (b' := (sp - 304#64) + 224#64) rfl rfl (by decide)]
  frame_perm

def Node (k : Nat) : Prop :=
  ∀ (s : State) (sk pk : List (BitVec 8)), sk.length = 32 →
    ∀ (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    s.pc = (if k = 0 then 0x227394#64 else 0x2270f0#64) →
    s.status = .Running → s.spAligned = true → s.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 0#5) →
    (s.readReg64 (.gpr 3#5)).truncate 32 = BitVec.ofNat 32 k →
    (∀ sf : State, sf.pc = 0x2273b4#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp → KeepRegs [27#5,28#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.readReg64 (.gpr 0#5)) ↦ₛ xmssS pk sk ((s.readReg64 (.gpr 6#5)).truncate 32) (s.readReg64 (.gpr 5#5)) k ((s.readReg64 (.gpr 2#5)).truncate 32)) ∗
         ((s.readReg64 (.gpr 4#5)) ↦ₛ C512.enc64 (seedSt512 pk)) ∗ (((s.readReg64 (.gpr 4#5)) + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
         ((s.readReg64 (.gpr 1#5)) ↦ₛ sk) ∗ RoX ∗ stackFrameAt s.sp (below k) ∗ memRegion s.sp 224 ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (memRegion (s.readReg64 (.gpr 0#5)) 32 ∗ ((s.readReg64 (.gpr 4#5)) ↦ₛ C512.enc64 (seedSt512 pk)) ∗ (((s.readReg64 (.gpr 4#5)) + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
         ((s.readReg64 (.gpr 1#5)) ↦ₛ sk) ∗ RoX ∗ stackFrameAt s.sp (below k) ∗ memRegion s.sp 224 ∗ F) post

theorem leaf (hw : subroutine_ok Harness.Text.textProg 0x228090#64 wotsSpec) : Node 0 := by
  intro s sk pk hsk F target post hpc hrun hal hout _ next
  have hcode := xmss_hasCode
  change s.pc = 0x227394#64 at hpc
  rw [memRegion_split' (b := s.sp) (N := 224) (n := 32) (k := 192) (b' := s.sp + 32#64) rfl rfl (by decide),
    memRegion_split' (b := s.sp + 32#64) (N := 192) (n := 28) (k := 164) (b' := s.sp + 60#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),Xmss16.ad_mem28]
  simp only [sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun o5 => ?_
  refine SepWP.exists_elim fun o4 => ?_
  refine SepWP.exists_elim fun o3 => ?_
  refine SepWP.exists_elim fun o2 => ?_
  refine SepWP.exists_elim fun o1 => ?_
  refine SepWP.exists_elim fun o0 => ?_
  simp only [Kg16.Ad]
  wp_sym_steps 8
  refine Harness.Sha2.Sched.pre_eq ?_ (call_wots hw _ (s.readReg64 (.gpr 0#5)) (s.readReg64 (.gpr 1#5)) (s.readReg64 (.gpr 4#5)) (s.sp + 32#64)
    sk pk ((s.readReg64 (.gpr 6#5)).truncate 32) (s.readReg64 (.gpr 5#5)) 0#32 ((s.readReg64 (.gpr 2#5)).truncate 32) 0#32 0#32 hsk
    (memRegion s.sp 32 ∗ memRegion (s.sp + 60#64) 164 ∗ F)
    0x2273b4#64 target post ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_  ?_)
  · simp only [wp_norm, Ad, RoX, below]; frame_perm
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf pf rf af sp cs
  have kept := KeepRegs.of_calleeSaved (rs := [27#5,28#5]) (by decide) cs
  refine SepWP.weaken_pre ?_ (next sf pf rf af (by simpa only [wp_norm] using sp)
    (KeepRegs.trans ⟨by intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp [wp_norm], by simp [wp_norm], by simp [wp_norm]⟩ kept))
  simp only [below,xmssS,RoX,wp_norm]
  rw [memRegion_split' (b := s.sp) (N := 224) (n := 32) (k := 192) (b' := s.sp + 32#64) rfl rfl (by decide),
    memRegion_split' (b := s.sp + 32#64) (N := 192) (n := 28) (k := 164) (b' := s.sp + 60#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  sep_frame_apply Harness.Alloc.entails_frame_left (Xmss16.ad_mem (s.sp + 32#64) (s.readReg64 (.gpr 5#5)) ((s.readReg64 (.gpr 6#5)).truncate 32) 0#32 ((s.readReg64 (.gpr 2#5)).truncate 32) 0#32 0#32)
  exact Entails.of_eq (by simp only [RoW, Tables,ThashVals16.Tab2];frame_perm)

end Harness.Sha2.Xmss32
