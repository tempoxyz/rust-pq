import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Domain
import Harness.Sha2.Kg16Specs
import Harness.Sha2.Chain16Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem hashOnce (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hsk : sk.length = 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214b50#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x214b84#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = (s.sp + 384#64) →
      t.readReg64 (.gpr 21#5) = 0x2002f0#64 → KeepRegsV [24#5, 26#5, 27#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 448#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 4848#64) ↦ₛ chainOut (seedSt pk) (skIn layer tree kp sk) zerosL onesL 35) ∗
       Zeros ∗
       Ones ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 448#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 4848#64) ↦ₛ skIn layer tree kp sk) ∗
       Zeros ∗
       Ones ∗
       KTab ∗
       stackFrameAt s.sp 816 ∗ F) post := by
  have hcode := sign16_hasCode
  wp_sym_steps 13
  refine Harness.Sha2.Sched.pre_eq ?_ (SkBlocks16.call_chain1 (Chain16.chain_ok hms hmc) _
    (s.sp + 448#64) (s.sp + 4848#64) (seedSt pk) (skIn layer tree kp sk)
    (seedSt_length _) (skIn_length _ _ _ _ hsk) F 0x214b84#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (by rw [ts];try simp only [wp_norm])
    (by rw [ct.2.1];simp [wp_norm]) (by rw [ct.2.2.1];simp [wp_norm]) ?_)
  · simp only [wp_norm]
  · obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29,cv⟩ := ct
    simp only [wp_norm] at c24 c26 c27 cv
    refine ⟨fun r h => ?_,trivial,cv⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> assumption

set_option maxRecDepth 36000 in
set_option maxHeartbeats 24000000 in
theorem clearDomain (hmc : MemcpyOk) (s : State)
    (pk sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hsk : sk.length = 16) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214b84#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = (s.sp + 384#64))
    (x21 : s.readReg64 (.gpr 21#5) = 0x2002f0#64)
    (next : ∀ t : State, t.pc = 0x214c2c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 4848#64) →
      t.readReg64 (.gpr 20#5) = (s.sp + 384#64) →
      t.readReg64 (.gpr 21#5) = 0x2002f0#64 → KeepRegsV [24#5, 26#5, 27#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 560#64) ↦ₛ (skRes (seedSt pk) layer tree 0#32 kp sk ++ List.replicate 2048 0#8)) ∗
       ((s.sp + 4848#64) ↦ₛ (skRes (seedSt pk) layer tree 0#32 kp sk ++ List.replicate 2048 0#8)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4848#64) ↦ₛ chainOut (seedSt pk) (skIn layer tree kp sk) zerosL onesL 35) ∗
       ((s.sp + 7088#64) ↦ₛ List.replicate 2048 0#8) ∗
       memRegion (s.sp + 560#64) 4288 ∗ F) post := by
  have sh : (skRes (seedSt pk) layer tree 0#32 kp sk).length = 2240 := skRes_length ..
  have hh : (skRes (seedSt pk) layer tree 0#32 kp sk ++ List.replicate 2048 0#8).length = 4288 := by rw [List.length_append,sh,List.length_replicate]
  rw [SkBlocks16.chain_eq _ _ _ _ _ hsk,SkBlocks16.blocks_cells]
  refine Harness.Sha2.Sched.pre_eq ?_ (setDomain s
    (SkBlocks16.TBr (s.sp + 4848#64) (SkBlocks16.preA layer tree) (fun i => SkBlocks16.postC kp (BitVec.ofNat 32 i) 0#32 (prfV (seedSt pk) layer tree kp sk i)) 35 ∗ ((s.sp + 7088#64) ↦ₛ List.replicate 2048 0#8) ∗ memRegion (s.sp + 560#64) 4288 ∗ F)
    target post hpc hrun hal ?_)
  · rw [show BitVec.extractLsb' 0 8 (5#32) = 5#8 from rfl];frame_perm
  intro u up ur ua us u0 u1 u2 u30 u19 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (SF.call_memcpy_n hmc u (s.sp + 560#64) (s.sp + 4848#64)
    (skRes (seedSt pk) layer tree 0#32 kp sk ++ List.replicate 2048 0#8) 4288 hh (by decide) F 0x214c2c#64 target post up ur ua u30 u0 u1 u2 ?_)
  · rw [pointsToBytes_append,sh,SkBlocks16.skres_eq,SkBlocks16.blocks_cells]
    rw [show BitVec.extractLsb' 0 8 (0#32) = 0#8 from rfl]
    simp only [BitVec.add_assoc,BitVec.reduceAdd];try frame_perm
  intro t tp tr ta ts ct _
  refine next t tp tr ta (ts.trans us) (ct.1.trans u19) (ct.2.1.trans ((ku.1 20#5 (by decide)).trans x20)) (ct.2.2.1.trans ((ku.1 21#5 (by decide)).trans x21))
    ((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.of_calleeSaved (by decide) ct))

end Harness.Sha2.Sign16
