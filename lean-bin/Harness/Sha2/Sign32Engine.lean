import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Sched
import Harness.Sha2.Sign32Round
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem init (s : State) (v : Spec.SHA256.State)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223adc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x17 : s.readReg64 (.gpr 17#5) = (s.sp + 616#64))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 v.2.1)
    (next : ∀ t : State, t.pc = 0x223b00#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 16#5) = 0x200708#64 →
      t.readReg64 (.gpr 17#5) = (s.sp + 616#64) →
      t.readReg64 (.gpr 8#5) = 0#64 →
      RegsC t v → KeepRegsV [17#5, 20#5, 21#5, 23#5, 30#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 88#64) ↦₃₂ v.2.1) ∗
       ((s.sp + 184#64) ↦₃₂ v.2.2.2.2.2.2.2) ∗
       ((s.sp + 188#64) ↦₃₂ v.2.2.2.2.2.2.1) ∗
       ((s.sp + 192#64) ↦₃₂ v.2.2.2.2.2.1) ∗
       ((s.sp + 196#64) ↦₃₂ v.2.2.2.2.1) ∗
       ((s.sp + 200#64) ↦₃₂ v.2.2.2.1) ∗
       ((s.sp + 216#64) ↦₃₂ v.2.2.1) ∗
       ((s.sp + 4936#64) ↦₃₂ v.1) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 88#64) ↦₃₂ v.2.1) ∗
       ((s.sp + 184#64) ↦₃₂ v.2.2.2.2.2.2.2) ∗
       ((s.sp + 188#64) ↦₃₂ v.2.2.2.2.2.2.1) ∗
       ((s.sp + 192#64) ↦₃₂ v.2.2.2.2.2.1) ∗
       ((s.sp + 196#64) ↦₃₂ v.2.2.2.2.1) ∗
       ((s.sp + 200#64) ↦₃₂ v.2.2.2.1) ∗
       ((s.sp + 216#64) ↦₃₂ v.2.2.1) ∗
       ((s.sp + 4936#64) ↦₃₂ v.1) ∗ F) post := by
  have hcode := sign32_hasCode
  wp_sym_steps 9
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [wp_norm] <;> assumption
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem compute (s : State) (blk : List (BitVec 8)) (v : Spec.SHA256.State)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223aa0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = (s.sp + 680#64))
    (x9 : s.readReg64 (.gpr 9#5) = 48#64)
    (x17 : s.readReg64 (.gpr 17#5) = (s.sp + 616#64))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 v.2.1)
    (next : ∀ (t : State) (r : Spec.SHA256.State), t.pc = 0x223b88#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      r = rounds (Spec.SHA256.schedule blk) v 64 → RegsC t r →
      t.readReg64 (.gpr 25#5) = BitVec.setWidth 64 r.2.1 →
      t.readReg64 (.gpr 26#5) = BitVec.setWidth 64 r.2.2.2.2.2.1 →
      KeepRegsV [17#5, 20#5, 21#5, 23#5, 30#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 616#64) 256 ∗
       ((s.sp + 88#64) ↦₃₂ v.2.1) ∗
       ((s.sp + 184#64) ↦₃₂ v.2.2.2.2.2.2.2) ∗
       ((s.sp + 188#64) ↦₃₂ v.2.2.2.2.2.2.1) ∗
       ((s.sp + 192#64) ↦₃₂ v.2.2.2.2.2.1) ∗
       ((s.sp + 196#64) ↦₃₂ v.2.2.2.2.1) ∗
       ((s.sp + 200#64) ↦₃₂ v.2.2.2.1) ∗
       ((s.sp + 216#64) ↦₃₂ v.2.2.1) ∗
       ((s.sp + 4936#64) ↦₃₂ v.1) ∗
       KTab ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (cellsO (s.sp + 616#64) 0 (arr (Spec.SHA256.blockWords blk) 0) ∗
       ((s.sp + 88#64) ↦₃₂ v.2.1) ∗
       ((s.sp + 184#64) ↦₃₂ v.2.2.2.2.2.2.2) ∗
       ((s.sp + 188#64) ↦₃₂ v.2.2.2.2.2.2.1) ∗
       ((s.sp + 192#64) ↦₃₂ v.2.2.2.2.2.1) ∗
       ((s.sp + 196#64) ↦₃₂ v.2.2.2.2.1) ∗
       ((s.sp + 200#64) ↦₃₂ v.2.2.2.1) ∗
       ((s.sp + 216#64) ↦₃₂ v.2.2.1) ∗
       ((s.sp + 4936#64) ↦₃₂ v.1) ∗
       KTab ∗ F) post := by
  refine sched_loop (s.sp + 616#64) (Spec.SHA256.blockWords blk) (blockWords_length _)
    48 0 s _ _ _ rfl (by decide) hpc hrun hal (by rw [x8];bv_omega) x9 ?_
  intro a ap ar aa asp ka
  obtain ⟨wl,hw⟩ : ∃ wl, wl = Spec.SHA256.schedule blk := ⟨_,rfl⟩
  have hl : wl.length = 64 := by rw [hw,schedule_length]
  refine Harness.Sha2.Sched.pre_eq ?_ (init a v
    (KTab ∗ cellsO (s.sp + 616#64) 0 (wl.map some) ∗ F) target post ap ar aa (by rw [(ka.1 17#5 (by decide)),asp];exact x17) ((ka.1 25#5 (by decide)).trans x25) ?_)
  · rw [asp,arr48_eq,cellsO_enc32,hw];simp only [Nat.mul_zero,BitVec.add_zero];try frame_perm
  intro b bp br ba bsp bK bpW bc rb kb
  refine Harness.Sha2.Sched.pre_eq ?_ (round_loop (s.sp + 616#64) wl hl v 64 0 b (((s.sp + 88#64) ↦₃₂ v.2.1) ∗
       ((s.sp + 184#64) ↦₃₂ v.2.2.2.2.2.2.2) ∗
       ((s.sp + 188#64) ↦₃₂ v.2.2.2.2.2.2.1) ∗
       ((s.sp + 192#64) ↦₃₂ v.2.2.2.2.2.1) ∗
       ((s.sp + 196#64) ↦₃₂ v.2.2.2.2.1) ∗
       ((s.sp + 200#64) ↦₃₂ v.2.2.2.1) ∗
       ((s.sp + 216#64) ↦₃₂ v.2.2.1) ∗
       ((s.sp + 4936#64) ↦₃₂ v.1) ∗ F) _ _
    rfl (by decide) bp br ba bK (by rw [bpW,asp]) bc rb ?_)
  · rw [asp];frame_perm
  intro t tp tr ta ts rt ta0 te0 kt
  have k : KeepRegsV [17#5, 20#5, 21#5, 23#5, 30#5] s t :=
    ((KeepRegsV.mono (by decide) ka.toV).trans kb).trans (KeepRegsV.mono (by decide) kt)
  refine SepWP.weaken_pre ?_ (next t (rounds wl v 64) tp tr ta (ts.trans (bsp.trans asp))
    (by rw [hw]) rt ta0 te0 k)
  rw [cellsO_enc32]
  simp only [Nat.mul_zero,BitVec.add_zero]
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 616#64))
    (by rw [enc32_length,hl] : (enc32 wl).length = 256)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Sign32
