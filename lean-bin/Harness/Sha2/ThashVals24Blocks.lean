import Harness.Sha2.ThashVals24Code
import Harness.Sha2.ThashVals24Base
import Harness.Perm
import Harness.Alloc.FinishGrowOk
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.ThashVals24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.C512
arm64_proof_prelude

/-- Straight-line prefix before a copy back into the state slot. -/
def CopyAt (pc ret : BitVec 64) : Prop :=
  ∀ (s : State) (F : SepProp) (tg : BitVec 64) (post : State → SepProp → Prop),
    s.pc = pc → s.status = .Running → s.spAligned = true →
    (∀ sf : State, sf.pc = 0x234370#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 .lr = ret → sf.readReg64 (.gpr 0#5) = (s.sp + 2320#64) →
      sf.readReg64 (.gpr 1#5) = (s.sp + 2384#64) → sf.readReg64 (.gpr 2#5) = 64#64 →
      KeepRegs [19#5, 24#5, 25#5, 26#5, 27#5, 28#5] s sf → SepWP Harness.Text.textProg tg sf F post) →
    SepWP Harness.Text.textProg tg s F post

def SetupAt (k : Nat) (pc ret : BitVec 64) : Prop :=
  ∀ (s : State) (F : SepProp) (tg : BitVec 64) (post : State → SepProp → Prop),
    s.pc = pc → s.status = .Running → s.spAligned = true →
    (∀ sf : State, sf.pc = 0x220dcc#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 .lr = ret →
      sf.readReg64 (.gpr 0#5) = (s.sp + 2384#64) → sf.readReg64 (.gpr 1#5) = (s.sp + 2320#64) →
      sf.readReg64 (.gpr 2#5) = (s.sp + 16#64) → sf.readReg64 (.gpr 3#5) = 2304#64 →
      sf.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (128 * k) →
      KeepRegs [19#5, 24#5, 25#5, 26#5, 27#5, 28#5] s sf → SepWP Harness.Text.textProg tg sf F post) →
    SepWP Harness.Text.textProg tg s F post

theorem transfer (hmc : MemcpyOk) {pc ret : BitVec 64} (move : CopyAt pc ret)
    (s : State) (bs : List (BitVec 8)) (h : bs.length = 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hp : s.pc = pc) (run : s.status = .Running) (al : s.spAligned = true)
    (next : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegs [19#5, 24#5, 25#5, 26#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf (((s.sp + 2320#64) ↦ₛ bs) ∗ memRegion (s.sp + 2384#64) 64 ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion (s.sp + 2320#64) 64 ∗ ((s.sp + 2384#64) ↦ₛ bs) ∗ F) post := by
  refine move s _ _ _ hp run al ?_
  intro u p r a sp lr d v n keep
  rw [show memRegion (s.sp + 2320#64) 64 = memRegion (s.sp + 2320#64) bs.length by rw [h]]
  refine call_memcpy hmc u _ _ bs (by omega) F ret _ _ p r a lr d v (by rw [h];exact n) ?_
  intro sf pc' run' al' sp' cs _
  refine SepWP.weaken_pre ?_ (next sf pc' run' al' (sp'.trans sp)
    (keep.trans (KeepRegs.of_calleeSaved (by decide) cs)))
  exact sepConj_mono_right (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length h))

theorem compressOne (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (src pc : BitVec 64)
    (st : List (BitVec 64)) (data : List (BitVec 8)) (k : Nat)
    (hs : st.length = 8) (hd : data.length = 2304) (hk : k < 18)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x220dcc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (lr : s.readReg64 .lr = pc)
    (a0 : s.readReg64 (.gpr 0#5) = (s.sp + 2384#64)) (a1 : s.readReg64 (.gpr 1#5) = src)
    (a2 : s.readReg64 (.gpr 2#5) = (s.sp + 16#64)) (a3 : s.readReg64 (.gpr 3#5) = 2304#64)
    (a4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (128 * k))
    (next : ∀ sf : State, sf.pc = pc → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegs [19#5, 24#5, 25#5, 26#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 2384#64) ↦ₛ (enc64 (SF.foldB st data (k+1)))) ∗ (src ↦ₛ (enc64 (SF.foldB st data k))) ∗ ((s.sp + 16#64) ↦ₛ data) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 2384#64) 64 ∗ (src ↦ₛ (enc64 (SF.foldB st data k))) ∗ ((s.sp + 16#64) ↦ₛ data) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗ F) post := by
  refine SF.call_c512 (c512_ok hms hmc) s _ _ _ (SF.foldB st data k) data (128*k)
    (by omega) (by omega) (SF.foldB_length _ _ hs k)
    F pc _ _ hpc hrun hal lr a0 a1 a2 (by rw [hd];exact a3) a4 ?_
  intro sf p r a sp cs
  refine Harness.Sha2.Sched.pre_eq ?_ (next sf p r a sp (KeepRegs.of_calleeSaved (by decide) cs))
  rw [SF.foldB_succ]
  rfl

/-- The unrolled compression chain, indexed by *blocks*, not the capacity of the workspace. -/
def Batch (i j : Nat) (pc ret : BitVec 64) : Prop :=
  ∀ (_hms : MemsetOk) (_hmc : MemcpyOk) (s : State) (st : List (BitVec 64)) (data : List (BitVec 8))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop), st.length = 8 → data.length = 2304 →
    s.pc = pc → s.status = .Running → s.spAligned = true →
    (∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp → KeepRegs [19#5, 24#5, 25#5, 26#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 2320#64) ↦ₛ C512.enc64 (SF.foldB st data j)) ∗
       memRegion (s.sp + 2384#64) 64 ∗ ((s.sp + 16#64) ↦ₛ data) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (((s.sp + 2320#64) ↦ₛ C512.enc64 (SF.foldB st data i)) ∗
       memRegion (s.sp + 2384#64) 64 ∗ ((s.sp + 16#64) ↦ₛ data) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗ F) post

theorem Batch.append {i j k : Nat} {pc mid ret : BitVec 64} (a : Batch i j pc mid)
    (b : Batch j k mid ret) : Batch i k pc ret := by
  intro hms hmc s st data F tg post hs hd hp run al next
  refine a hms hmc s st data F tg post hs hd hp run al ?_
  intro u pu ru au su ku
  rw [← su]
  refine b hms hmc u st data F tg post hs hd pu ru au ?_
  intro v p r a sv kv
  rw [su]
  exact next v p r a (sv.trans su) (ku.trans kv)

theorem block {k : Nat} {pc m ret : BitVec 64} (hk : k < 18)
    (setup : SetupAt k pc m) (move : CopyAt m ret) : Batch k (k+1) pc ret := by
  intro hms hmc s st data F tg post hs hd hp run al next
  have hl : (enc64 (SF.foldB st data k)).length = 64 := by rw [enc64_length,SF.foldB_length _ _ hs]
  refine setup s _ _ _ hp run al ?_
  intro u pu ru au su lr d r a l i ku
  refine Harness.Sha2.Sched.pre_eq ?_ (compressOne hms hmc u (s.sp + 2320#64) m st data k hs hd hk
    F _ _ pu ru au lr (by rw [su];exact d) r (by rw [su];exact a) l i ?_)
  · rw [su]; frame_perm
  intro v p r' a' sv kv
  refine SepWP.weaken_pre ?_ (transfer hmc move v (enc64 (SF.foldB st data (k+1)))
    (by rw [enc64_length,SF.foldB_length _ _ hs]) (((s.sp + 16#64) ↦ₛ data) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s.sp 1376 ∗ F)
    _ _ p r' a' ?_)
  · rw [sv,su]
    sep_frame_apply Harness.Alloc.entails_frame_left
      (pointsToBytes_entails_memRegion_of_length (a := s.sp + 2320#64) hl)
    exact Entails.of_eq (by frame_perm)
  intro sf pf rf af sp kf
  rw [sv,su]
  exact next sf pf rf af (sp.trans (sv.trans su)) ((ku.trans kv).trans kf)

end Harness.Sha2.ThashVals24
