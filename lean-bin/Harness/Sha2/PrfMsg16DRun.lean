import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.PrfMsg16Math
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Sha256FromR1
import Harness.Sha2.SchedLoop
import Harness.Sha2.PrfMsg16DInit
open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched Harness.Sha2.SF256 KeccakBin.Round
namespace Harness.Sha2.PrfMsg16.D
arm64_proof_prelude

set_option maxHeartbeats 24000000 in
theorem compute (s : State) (blk : List (BitVec 8)) (v : Spec.SHA256.State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215b04#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = (s.sp + 752#64))
    (x8 : s.readReg64 (.gpr 8#5) = 48#64)
    (x22 : s.readReg64 (.gpr 22#5) = 0x200708#64)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 v.1)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 v.2.1)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 v.2.2.1)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 v.2.2.2.1)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 v.2.2.2.2.1)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 v.2.2.2.2.2.1)
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.setWidth 64 v.2.2.2.2.2.2.1)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 v.2.2.2.2.2.2.2)
    (next : ∀ (t : State) (r : Spec.SHA256.State), t.pc = 0x215c44#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      r = rounds (Spec.SHA256.schedule blk) (addIV v) 64 → RegsC t r →
      t.readReg64 (.gpr 0#5) = BitVec.setWidth 64 r.2.1 →
      t.readReg64 (.gpr 2#5) = BitVec.setWidth 64 r.2.2.2.2.2.1 →
      t.readReg64 (.gpr 13#5) = BitVec.setWidth 64 (addIV v).1 →
      t.readReg64 (.gpr 11#5) = BitVec.setWidth 64 (addIV v).2.1 →
      t.readReg64 (.gpr 9#5) = BitVec.setWidth 64 (addIV v).2.2.1 →
      t.readReg64 (.gpr 8#5) = BitVec.setWidth 64 (addIV v).2.2.2.1 →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 688#64) 256 ∗
       KTab ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (cellsO (s.sp + 688#64) 0 (arr (Spec.SHA256.blockWords blk) 0) ∗
       KTab ∗ F) post := by
  refine sched_loop (s.sp + 688#64) (Spec.SHA256.blockWords blk) (blockWords_length _)
    48 0 s _ _ _ rfl (by decide) hpc hrun hal (by rw [x20];bv_omega) x8 ?_
  intro a ap ar aa asp ka
  refine init a v _ _ _ ap ar aa (by rw [ka.1 22#5 (by decide),x22]) (by rw [ka.1 29#5 (by decide),x29]) (by rw [ka.1 28#5 (by decide),x28]) (by rw [ka.1 25#5 (by decide),x25]) (by rw [ka.1 26#5 (by decide),x26]) (by rw [ka.1 23#5 (by decide),x23]) (by rw [ka.1 27#5 (by decide),x27]) (by rw [ka.1 24#5 (by decide),x24]) (by rw [ka.1 21#5 (by decide),x21]) ?_
  intro b bp br ba bsp bK bpW bc rb b13 b11 b9 b8 kb
  obtain ⟨wl,hw⟩ : ∃ wl, wl = Spec.SHA256.schedule blk := ⟨_, rfl⟩
  have hl : wl.length = 64 := by rw [hw,schedule_length]
  refine Harness.Sha2.Sched.pre_eq ?_ (round_loop (s.sp + 688#64) wl hl (addIV v) 64 0 b F _ _
    rfl (by decide) bp br ba bK (by rw [bpW,asp]) bc rb ?_)
  · rw [arr48_eq, cellsO_enc32, hw];simp only [Nat.mul_zero,BitVec.add_zero];ac_rfl
  intro t tp tr ta ts rt ta0 te0 kt
  have k : calleeSavedVRegs t = calleeSavedVRegs s :=
    kt.2.2.trans (kb.trans ka.2.2)
  refine SepWP.weaken_pre ?_ (next t (rounds wl (addIV v) 64) tp tr ta (ts.trans (bsp.trans asp))
    (by rw [hw]) rt ta0 te0 ((kt.1 13#5 (by decide)).trans b13) ((kt.1 11#5 (by decide)).trans b11) ((kt.1 9#5 (by decide)).trans b9) ((kt.1 8#5 (by decide)).trans b8) k)
  rw [cellsO_enc32]
  simp only [Nat.mul_zero,BitVec.add_zero]
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 688#64))
    (by rw [enc32_length,hl] : (enc32 wl).length = 256)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.PrfMsg16.D
