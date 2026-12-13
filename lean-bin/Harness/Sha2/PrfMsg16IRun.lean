import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.PrfMsg16Math
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Sha256FromR1
import Harness.Sha2.SchedLoop
import Harness.Sha2.PrfMsg16IInit
open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
namespace Harness.Sha2.PrfMsg16.I
arm64_proof_prelude

set_option maxHeartbeats 24000000 in
theorem compute (s : State) (blk : List (BitVec 8)) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215704#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = (s.sp + 240#64))
    (x5 : s.readReg64 (.gpr 5#5) = 48#64)
    (next : ∀ (t : State) (r : Spec.SHA256.State), t.pc = 0x215818#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      r = rounds (Spec.SHA256.schedule blk) HMsg16.st0 64 → RegsC t r →
      t.readReg64 (.gpr 26#5) = BitVec.setWidth 64 r.2.1 →
      t.readReg64 (.gpr 7#5) = BitVec.setWidth 64 r.2.2.2.2.2.1 →
      t.readReg64 (.gpr 22#5) = 0x200708#64 →
      KeepRegsV [0#5, 1#5, 2#5, 3#5, 4#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 20#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 176#64) 256 ∗
       KTab ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (cellsO (s.sp + 176#64) 0 (arr (Spec.SHA256.blockWords blk) 0) ∗
       KTab ∗ F) post := by
  refine sched_loop (s.sp + 176#64) (Spec.SHA256.blockWords blk) (blockWords_length _)
    48 0 s _ _ _ rfl (by decide) hpc hrun hal (by rw [x22];bv_omega) x5 ?_
  intro a ap ar aa asp ka
  refine init a _ _ _ ap ar aa  ?_
  intro b bp br ba bsp bK bpW bc rb  kb
  obtain ⟨wl,hw⟩ : ∃ wl, wl = Spec.SHA256.schedule blk := ⟨_, rfl⟩
  have hl : wl.length = 64 := by rw [hw,schedule_length]
  refine Harness.Sha2.Sched.pre_eq ?_ (round_loop (s.sp + 176#64) wl hl HMsg16.st0 64 0 b F _ _
    rfl (by decide) bp br ba bK (by rw [bpW,asp]) bc rb ?_)
  · rw [arr48_eq, cellsO_enc32, hw];simp only [Nat.mul_zero,BitVec.add_zero];ac_rfl
  intro t tp tr ta ts rt ta0 te0 kt
  have k : KeepRegsV [0#5, 1#5, 2#5, 3#5, 4#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 20#5] s t :=
    (ka.toV.trans kb).trans (kt.mono (by decide))
  refine SepWP.weaken_pre ?_ (next t (rounds wl HMsg16.st0 64) tp tr ta (ts.trans (bsp.trans asp))
    (by rw [hw]) rt ta0 te0 ((kt.1 22#5 (by decide)).trans bK) k)
  rw [cellsO_enc32]
  simp only [Nat.mul_zero,BitVec.add_zero]
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 176#64))
    (by rw [enc32_length,hl] : (enc32 wl).length = 256)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.PrfMsg16.I
