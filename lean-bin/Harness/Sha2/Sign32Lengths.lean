import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Kg32Specs
import Harness.Sha2.Xpk32Spec
import Harness.Shake.Xpk32Pro
import Harness.Shake.WDig32Ok
import Harness.Sha2.SignRegs
import Harness.Sha2.Arena
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32 Harness.Sha2.Chunks
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem lengths (hmc : MemcpyOk) (s : State) (msg : List (BitVec 8))
    (lo : Nat) (hmsg : msg.length = 32) (hf : lo+1800 ≤ 0x1000000)
    (layer kp : BitVec 32) (tree : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223378#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 layer)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 kp)
    (next : ∀ (t : State) (c pos off : Nat), lo ≤ pos → pos+268 ≤ off → off ≤ 0x1000000 → off ≤ lo+1800 →
      t.pc = 0x22339c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 592#64) ↦₆₄ BitVec.ofNat 64 c) ∗
       ((s.sp + 600#64) ↦₆₄ newPtr1 pos) ∗
       ((s.sp + 608#64) ↦₆₄ 67#64) ∗
       (newPtr1 pos ↦ₛ Shake.WDig.enc (Shake.WDig32.wdig msg)) ∗
       memRegion (newPtr1 lo) (pos-lo) ∗
       memRegion (newPtr1 (pos+268)) (off-(pos+268)) ∗
       ((s.sp + 528#64) ↦ₛ msg) ∗
       HeapAt off ∗
       stackFrameAt s.sp 224 ∗
       Ad (s.sp + 560#64) layer tree 0#32 kp 0#32 0#32 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 592#64) 24 ∗
       ((s.sp + 528#64) ↦ₛ msg) ∗
       HeapAt lo ∗
       stackFrameAt s.sp 224 ∗
       memRegion (s.sp + 560#64) 8 ∗
       memRegion (s.sp + 568#64) 4 ∗
       memRegion (s.sp + 572#64) 4 ∗
       memRegion (s.sp + 576#64) 4 ∗
       memRegion (s.sp + 580#64) 4 ∗
       memRegion (s.sp + 584#64) 4 ∗ F) post := by
  have hcode := sign32_hasCode
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z584 => ?_
  refine SepWP.exists_elim fun z580 => ?_
  refine SepWP.exists_elim fun z576 => ?_
  refine SepWP.exists_elim fun z572 => ?_
  refine SepWP.exists_elim fun z568 => ?_
  refine SepWP.exists_elim fun z560 => ?_
  wp_sym_steps 9
  refine Harness.Sha2.Sched.pre_eq ?_ (Shake.Xpk32.call_wdig32 (Shake.WDig32.wdig32_ok (go_ok hmc) (dr_ok hmc))
    _ (s.sp + 592#64) (s.sp + 528#64) msg lo hmsg hf
    (((s.sp + 560#64) ↦₆₄ tree) ∗
       ((s.sp + 568#64) ↦₃₂ layer) ∗
       ((s.sp + 572#64) ↦₃₂ 0#32) ∗
       ((s.sp + 576#64) ↦₃₂ kp) ∗
       ((s.sp + 580#64) ↦₃₂ 0#32) ∗
       ((s.sp + 584#64) ↦₃₂ 0#32) ∗ F) 0x22339c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm];try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  intro t tp tr ta ts ct c pos off a b e f
  refine Harness.Sha2.Sched.pre_eq ?_ (next t c pos off a b e f tp tr ta (by rw [ts];try simp [wp_norm]) ?_)
  · simp only [newPtr1,Ad,wp_norm,BitVec.add_assoc,BitVec.reduceAdd];try frame_perm
  have h := Signing.saved ct
  refine ⟨fun r m => ?_,trivial,?_⟩
  · rw [h.1 r m]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · rw [h.2.2];simp [wp_norm]

theorem finishDigits (sp : BitVec 64) (msg : List (BitVec 8)) (hmsg : msg.length = 32)
    (lo c pos off : Nat) (hl : lo ≤ pos) (hp : pos+268 ≤ off) (ho : off ≤ 0x1000000) :
    ((sp + 592#64) ↦₆₄ BitVec.ofNat 64 c) ∗
       ((sp + 600#64) ↦₆₄ newPtr1 pos) ∗
       ((sp + 608#64) ↦₆₄ 67#64) ∗
       (newPtr1 pos ↦ₛ Shake.WDig.enc (Shake.WDig32.wdig msg)) ∗
       memRegion (newPtr1 lo) (pos-lo) ∗
       memRegion (newPtr1 (pos+268)) (off-(pos+268)) ⊢ memRegion (sp + 592#64) 24 ∗ memRegion (newPtr1 lo) (off-lo) := by
  have hlen : (Shake.WDig.enc (Shake.WDig32.wdig msg)).length = 268 := by
    rw [Shake.WDig.enc_length,Shake.Xpk32.wdig_length _ hmsg]
  have cols := Mgf.cells24 (sp + 592#64) (BitVec.ofNat 64 c) (newPtr1 pos) 67#64
  simp only [BitVec.add_assoc,BitVec.reduceAdd] at cols
  refine Mgf.ent1 (by sep_focus) cols ?_
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := newPtr1 pos) hlen) ?_
  refine Entails.of_eq ?_
  rw [← Buf.join lo pos off hl (by omega) ho, show off-pos = 268+(off-(pos+268)) by omega,
    Buf.adjacent pos 268 _ (by omega)];frame_perm

end Harness.Sha2.Sign32
