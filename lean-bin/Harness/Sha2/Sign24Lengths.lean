import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Kg24Specs
import Harness.Sha2.Xpk24Spec
import Harness.Shake.Xpk24Pro
import Harness.Shake.WDig24Ok
import Harness.Sha2.SignRegs
import Harness.Sha2.Arena
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg24 Harness.Sha2.Chunks
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem lengths (hmc : MemcpyOk) (s : State) (msg : List (BitVec 8))
    (lo : Nat) (hmsg : msg.length = 24) (hf : lo+1400 ≤ 0x1000000)

    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21c168#64) (hrun : s.status = .Running) (hal : s.spAligned = true)

    (next : ∀ (t : State) (c pos off : Nat), lo ≤ pos → pos+204 ≤ off → off ≤ 0x1000000 → off ≤ lo+1400 →
      t.pc = 0x21c174#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 664#64) ↦₆₄ BitVec.ofNat 64 c) ∗
       ((s.sp + 672#64) ↦₆₄ newPtr1 pos) ∗
       ((s.sp + 680#64) ↦₆₄ 51#64) ∗
       (newPtr1 pos ↦ₛ Shake.WDig.enc (Shake.WDig24.wdig msg)) ∗
       memRegion (newPtr1 lo) (pos-lo) ∗
       memRegion (newPtr1 (pos+204)) (off-(pos+204)) ∗
       ((s.sp + 640#64) ↦ₛ msg) ∗
       HeapAt off ∗
       stackFrameAt s.sp 224 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 664#64) 24 ∗
       ((s.sp + 640#64) ↦ₛ msg) ∗
       HeapAt lo ∗
       stackFrameAt s.sp 224 ∗ F) post := by
  have hcode := sign24_hasCode

  wp_sym_steps 3
  refine Harness.Sha2.Sched.pre_eq ?_ (Shake.Xpk24.call_wdig24 (Shake.WDig24.wdig24_ok (go_ok hmc) (dr_ok hmc))
    _ (s.sp + 664#64) (s.sp + 640#64) msg lo hmsg hf
    F 0x21c174#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm];try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  intro t tp tr ta ts ct c pos off a b e f
  refine Harness.Sha2.Sched.pre_eq ?_ (next t c pos off a b e f tp tr ta (by rw [ts];try simp [wp_norm]) ?_)
  · simp only [newPtr1,wp_norm,BitVec.add_assoc,BitVec.reduceAdd];try frame_perm
  have h := Signing.saved ct
  refine ⟨fun r m => ?_,trivial,?_⟩
  · rw [h.1 r m]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · rw [h.2.2];simp [wp_norm]

theorem finishDigits (sp : BitVec 64) (msg : List (BitVec 8)) (hmsg : msg.length = 24)
    (lo c pos off : Nat) (hl : lo ≤ pos) (hp : pos+204 ≤ off) (ho : off ≤ 0x1000000) :
    ((sp + 664#64) ↦₆₄ BitVec.ofNat 64 c) ∗
       ((sp + 672#64) ↦₆₄ newPtr1 pos) ∗
       ((sp + 680#64) ↦₆₄ 51#64) ∗
       (newPtr1 pos ↦ₛ Shake.WDig.enc (Shake.WDig24.wdig msg)) ∗
       memRegion (newPtr1 lo) (pos-lo) ∗
       memRegion (newPtr1 (pos+204)) (off-(pos+204)) ⊢ memRegion (sp + 664#64) 24 ∗ memRegion (newPtr1 lo) (off-lo) := by
  have hlen : (Shake.WDig.enc (Shake.WDig24.wdig msg)).length = 204 := by
    rw [Shake.WDig.enc_length,Shake.Xpk24.wdig_length _ hmsg]
  have cols := Mgf.cells24 (sp + 664#64) (BitVec.ofNat 64 c) (newPtr1 pos) 51#64
  simp only [BitVec.add_assoc,BitVec.reduceAdd] at cols
  refine Mgf.ent1 (by sep_focus) cols ?_
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := newPtr1 pos) hlen) ?_
  refine Entails.of_eq ?_
  rw [← Buf.join lo pos off hl (by omega) ho, show off-pos = 204+(off-(pos+204)) by omega,
    Buf.adjacent pos 204 _ (by omega)];frame_perm

end Harness.Sha2.Sign24
