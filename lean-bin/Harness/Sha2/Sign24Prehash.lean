import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Domain
import Harness.Sha2.Kg24Specs
import Harness.Sha2.Chain24Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem hashOnce (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hsk : sk.length = 24)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21c6e8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x21c71c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 496#64) →
      t.readReg64 (.gpr 20#5) = 0x2002f0#64 → KeepRegsV [24#5, 26#5, 27#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 560#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 4976#64) ↦ₛ chainOut (seedSt pk) (skIn layer tree kp sk) zerosL onesL 51) ∗
       Zeros ∗
       Ones ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 560#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 4976#64) ↦ₛ skIn layer tree kp sk) ∗
       Zeros ∗
       Ones ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗ F) post := by
  have hcode := sign24_hasCode
  wp_sym_steps 13
  refine Harness.Sha2.Sched.pre_eq ?_ (SkBlocks24.call_chain1 (Chain24.chain_ok hms hmc) _
    (s.sp + 560#64) (s.sp + 4976#64) (seedSt pk) (skIn layer tree kp sk)
    (seedSt_length _) (skIn_length _ _ _ _ hsk) F 0x21c71c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
    (by rw [ct.1];simp [wp_norm]) (by rw [ct.2.1];simp [wp_norm]) ?_)
  · simp only [wp_norm]
  · obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29,cv⟩ := ct
    simp only [wp_norm] at c24 c26 c27 cv
    refine ⟨fun r h => ?_,trivial,cv⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> assumption

set_option maxRecDepth 36000 in
set_option maxHeartbeats 24000000 in
theorem clearDomain (hmc : MemcpyOk) (s : State)
    (pk sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hsk : sk.length = 24) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21c71c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 496#64))
    (x20 : s.readReg64 (.gpr 20#5) = 0x2002f0#64)
    (next : ∀ t : State, t.pc = 0x21c804#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 496#64) →
      t.readReg64 (.gpr 20#5) = 0x2002f0#64 → KeepRegsV [24#5, 26#5, 27#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 688#64) ↦ₛ (skRes (seedSt pk) layer tree 0#32 kp sk ++ List.replicate 1024 0#8)) ∗
       ((s.sp + 4976#64) ↦ₛ (skRes (seedSt pk) layer tree 0#32 kp sk ++ List.replicate 1024 0#8)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 4976#64) ↦ₛ chainOut (seedSt pk) (skIn layer tree kp sk) zerosL onesL 51) ∗
       ((s.sp + 8240#64) ↦ₛ List.replicate 1024 0#8) ∗
       memRegion (s.sp + 688#64) 4288 ∗ F) post := by
  have sh : (skRes (seedSt pk) layer tree 0#32 kp sk).length = 3264 := skRes_length ..
  have hh : (skRes (seedSt pk) layer tree 0#32 kp sk ++ List.replicate 1024 0#8).length = 4288 := by rw [List.length_append,sh,List.length_replicate]
  rw [SkBlocks24.chain_eq _ _ _ _ _ hsk,SkBlocks24.blocks_cells]
  refine Harness.Sha2.Sched.pre_eq ?_ (setDomain s
    (SkBlocks24.TBr (s.sp + 4976#64) (SkBlocks24.preA layer tree) (fun i => SkBlocks24.postC kp (BitVec.ofNat 32 i) 0#32 (prfV (seedSt pk) layer tree kp sk i)) 51 ∗ ((s.sp + 8240#64) ↦ₛ List.replicate 1024 0#8) ∗ memRegion (s.sp + 688#64) 4288 ∗ F)
    target post hpc hrun hal ?_)
  · rw [show BitVec.extractLsb' 0 8 (5#32) = 5#8 from rfl];frame_perm
  intro u up ur ua us u0 u1 u2 u30 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (SF.call_memcpy_n hmc u (s.sp + 688#64) (s.sp + 4976#64)
    (skRes (seedSt pk) layer tree 0#32 kp sk ++ List.replicate 1024 0#8) 4288 hh (by decide) F 0x21c804#64 target post up ur ua u30 u0 u1 u2 ?_)
  · rw [pointsToBytes_append,sh,SkBlocks24.skres_eq,SkBlocks24.blocks_cells]
    rw [show BitVec.extractLsb' 0 8 (0#32) = 0#8 from rfl]
    simp only [BitVec.add_assoc,BitVec.reduceAdd];try frame_perm
  intro t tp tr ta ts ct _
  refine next t tp tr ta (ts.trans us) (ct.1.trans ((ku.1 19#5 (by decide)).trans x19)) (ct.2.1.trans ((ku.1 20#5 (by decide)).trans x20))
    ((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.of_calleeSaved (by decide) ct))

end Harness.Sha2.Sign24
