import Harness.Sha2.Fors32Code
import Harness.Sha2.FBatch32Ok
import Harness.Sha2.Kg16Specs
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Xmss16Rec
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.Fors32Address
import Harness.Sha2.ThashVals16NeonA
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.FTreeReverse
import Harness.Sha2.Xmss32Pair
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fors32
open KeccakBin KeccakBin.Round Harness.Adrs Harness.Sha2.FTree Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32 Harness.Sha2.FBatch32 Harness.Sha2.ThashVals16
arm64_proof_prelude

theorem natural (i : Nat) (h : i < 2^32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 i) = BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem pad (s : State) (d : Info) (out : BitVec 64) (i z : Nat) (f : Fits i (z+1)) (hz : z+1 < 32) (hms : MemsetOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224ae4#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (r : Hold s d out i (z+1))
    (next : ∀ t : State, t.pc = 0x220dcc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 0#5) = (s.sp + 160#64) →
      t.readReg64 (.gpr 1#5) = d.seed →
      t.readReg64 (.gpr 2#5) = (s.sp + 32#64) →
      t.readReg64 (.gpr 3#5) = 128#64 →
      t.readReg64 (.gpr 4#5) = 0#64 →
      t.readReg64 (.gpr 22#5) = out →
      t.readReg64 (.gpr 30#5) = 0x224c7c#64 →
      KeepRegs [27#5, 28#5] s t → SepWP Harness.Text.textProg target t
      (((s.sp + 32#64) ↦ₛ pairBlk (adc 0#32 d.tree 3#32 d.kp (BitVec.ofNat 32 (z+1)) (BitVec.ofNat 32 i)) (node d z (2*i)) (node d z (2*i+1))) ∗
       d.A ∗ Tables ∗ Tab2 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 54#64) ↦ₛ node d z (2*i)) ∗
       ((s.sp + 86#64) ↦ₛ node d z (2*i+1)) ∗
       d.A ∗ Tables ∗ Tab2 ∗
       memRegion (s.sp + 32#64) 22 ∗
       memRegion (s.sp + 118#64) 42 ∗ F) post := by
  have lim := f.bound
  have hcode := fors32_hasCode
  obtain ⟨x19, x20, x21, x22, x23, x24, x25⟩ := r
  rw [memRegion_split' (b := (s.sp + 118#64)) (N := 42) (n := 1) (k := 41)
      (b' := (s.sp + 119#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 119#64)) (N := 41) (n := 39) (k := 2)
      (b' := (s.sp + 158#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [Info.A,sepConj_assoc]
  wp_sym_steps 6
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memset hms _ (s.sp + 119#64) 0#8 39 (by decide)
    (((s.sp + 54#64) ↦ₛ node d z (2*i)) ∗
       ((s.sp + 86#64) ↦ₛ node d z (2*i+1)) ∗
       d.A ∗ Tables ∗ Tab2 ∗
       memRegion (s.sp + 32#64) 22 ∗
       memRegion (s.sp + 118#64) 1 ∗
       memRegion (s.sp + 158#64) 2 ∗ F) 0x224afc#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Info.A,Tables,Tab2];frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua us c _
  have cu : KeepRegs [27#5, 28#5] s u := by
    refine KeepRegs.trans ?_ (KeepRegs.of_calleeSaved (by decide) c)
    refine ⟨fun j hj => ?_,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
  simp only [CalleeSavedPreserved,wp_norm] at c us
  refine Harness.Sha2.Sched.pre_eq ?_ (prepare u d out (BitVec.ofNat 32 (z+1)) (BitVec.ofNat 32 i)
    (((s.sp + 54#64) ↦ₛ node d z (2*i)) ∗
       ((s.sp + 86#64) ↦ₛ node d z (2*i+1)) ∗
       ((s.sp + 119#64) ↦ₛ List.replicate 39 0#8) ∗ F) target post up ur ua ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [us];frame_perm
  · rw [c.1];assumption
  · rw [c.2.1];assumption
  · rw [c.2.2.1]
  · rw [c.2.2.2.1];assumption
  · rw [c.2.2.2.2.1,us];assumption
  · rw [c.2.2.2.2.2.1,natural _ (by omega)];assumption
  · rw [c.2.2.2.2.2.2.1,natural _ (by omega)];assumption
  · rw [c.2.2.2.2.2.2.2.1]
  intro t tp tr ta ts t0 t1 t2 t3 t4 t22 t30 kt
  rw [us] at t0 t2
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) t0 t1 t2 t3 t4 t22 t30 (cu.trans kt))
  rw [Xmss32.packed _ _ _ _ (adc_length ..) (node_len ..) (node_len ..),us]
  frame_perm

end Harness.Sha2.Fors32
