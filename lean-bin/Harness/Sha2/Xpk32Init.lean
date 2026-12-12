import Harness.Sha2.Xpk32Code
import Harness.Shake.Xmss16Node
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Xpk32Ready
import Harness.Sha2.Xpk32Enter
import Harness.Shake.Xpk32Ok
import Harness.Alloc.GrowOne
import Harness.Alloc.DoReserve
import Harness.Sha2.Kg32Specs
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs KeccakBin.Round Harness.Sha2.Sched Harness.Alloc
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

theorem zeroing (hms : MemsetOk) (s : State) (sigp : BitVec 64) (len : Nat) (tree : BitVec 64) (kp : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227420#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x24 : s.readReg64 (.gpr 24#5) = tree)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (kp))
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len)
    (x26 : s.readReg64 (.gpr 26#5) = sigp)
    (next : ∀ t : State, t.pc = 0x227434#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 (.gpr 24#5) = tree →
      t.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (kp) →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 26#5) = sigp →
      t.readReg64 (.gpr 19#5) = (t.sp + 336#64) →
      SepWP Harness.Text.textProg target t
      (((s.sp + 336#64) ↦ₛ List.replicate 4288 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 336#64) 4288 ∗ F) post := by
  have hcode := xpk32_hasCode
  wp_sym_steps 5
  refine call_memset hms _ (s.sp + 336#64) 0#8 4288 (by decide) F 0x227434#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts cs _
  obtain ⟨c19, _, c21, c22, _, c24, _, c26, _, _, _, cv⟩ := cs
  simp only [wp_norm] at ts cv c24 c21 c22 c26 c19
  refine next t tp tr ta ts cv ?_ ?_ ?_ ?_ ?_
  · exact c24.trans x24
  · exact c21.trans x21
  · exact c22.trans x22
  · exact c26.trans x26
  · rw [c19,ts]

theorem do_digits (hmc : MemcpyOk) (s : State) (sigp msgp : BitVec 64)
    (msg : List (BitVec 8)) (len off0 : Nat) (tree : BitVec 64) (kp : BitVec 32)
    (hm : msg.length = 32) (hoff : off0 + 1800 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22600c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (lr : s.readReg64 .lr = 0x227420#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 312#64))
    (x1 : s.readReg64 (.gpr 1#5) = msgp)
    (x24 : s.readReg64 (.gpr 24#5) = tree)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (kp))
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len)
    (x26 : s.readReg64 (.gpr 26#5) = sigp)
    (next : ∀ (t : State) (capF pOff off : Nat), t.pc = 0x227420#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 (.gpr 24#5) = tree →
      t.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (kp) →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 26#5) = sigp →
      off0 ≤ pOff → pOff + 268 ≤ off → off ≤ 0x1000000 → off ≤ off0 + 1800 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
       ((s.sp + 320#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
       ((s.sp + 328#64) ↦₆₄ 67#64) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + 268)) (off - (pOff + 268)) ∗
       HeapAt off ∗
       ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       (msgp ↦ₛ msg) ∗
       stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 312#64) 24 ∗
       (msgp ↦ₛ msg) ∗
       HeapAt off0 ∗
       stackFrameAt s.sp skbFrame ∗ F) post := by
  have div : stackFrameAt s.sp skbFrame = stackFrameAt s.sp 224 ∗ stackFrameAt (s.sp - 224#64) 5088 :=
    stackFrameAt_split s.sp 224 5088
  rw [div]
  refine Harness.Sha2.Sched.pre_eq ?_ (Harness.Shake.Xpk32.call_wdig32
    (Harness.Shake.WDig32.wdig32_ok (go_ok hmc) (dr_ok hmc)) s (s.sp + 312#64) msgp msg off0 hm hoff
    (stackFrameAt (s.sp - 224#64) 5088 ∗ F) 0x227420#64 target post hpc hrun hal lr x0 x1 ?_)
  · frame_perm
  intro t tp tr ta ts cs capF pOff off a b c d
  obtain ⟨_, _, c21, c22, _, c24, _, c26, _, _, _, cv⟩ := cs
  refine Harness.Sha2.Sched.pre_eq ?_ (next t capF pOff off tp tr ta ts cv (c24.trans x24) (c21.trans x21) (c22.trans x22) (c26.trans x26) a b c d)
  rw [div]
  simp only [digits,BitVec.add_assoc,BitVec.reduceAdd]
  frame_perm

end Harness.Sha2.Xpk32
