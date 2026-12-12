import Harness.Sha2.Xpk16Init
import Harness.Sha2.Xpk16Reconstruct
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc
arm64_proof_prelude

theorem prepare (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (sigp msgp : BitVec 64) (msg : List (BitVec 8))
    (len off0 : Nat) (tree : BitVec 64) (kp : BitVec 32)
    (hm : msg.length = 16) (hoff : off0 + 1200 ≤ 0x1000000) (hL : len < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217d2c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (lr : s.readReg64 .lr = 0x218d54#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 184#64))
    (x1 : s.readReg64 (.gpr 1#5) = msgp)
    (x19 : s.readReg64 (.gpr 19#5) = tree)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (kp))
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (x26 : s.readReg64 (.gpr 26#5) = sigp)
    (next : ∀ (t : State) (capF pOff off : Nat), t.pc = 0x218e18#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Regs t sigp len tree kp 0 →
      off0 ≤ pOff → pOff + 140 ≤ off → off ≤ 0x1000000 → off ≤ off0 + 1200 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 24#64) ↦₆₄ sigp) ∗
       ((s.sp + 56#64) ↦₆₄ tree) ∗
       ((s.sp + 64#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 72#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 8 16))) ∗
       ((s.sp + 88#64) ↦₆₄ 0#64) ∗
       ((s.sp + 96#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 16 16))) ∗
       ((s.sp + 104#64) ↦₆₄ 0#64) ∗
       ((s.sp + 112#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 24 16))) ∗
       ((s.sp + 120#64) ↦₆₄ 0#64) ∗
       ((s.sp + 128#64) ↦₆₄ (((be32 kp).extractLsb' 24 16) ++ ((be32 kp).extractLsb' 16 16) ++ ((be32 kp).extractLsb' 8 16) ++ ((be32 kp).extractLsb' 0 16))) ∗
       ((s.sp + 136#64) ↦₆₄ 0#64) ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 (len / 16)) ∗
       Tables ∗
       ((s.sp + 208#64) ↦ₛ List.replicate 4288 0#8) ∗
       ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
       ((s.sp + 192#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
       ((s.sp + 200#64) ↦₆₄ 35#64) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + 140)) (off - (pOff + 140)) ∗
       HeapAt off ∗
       ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       (msgp ↦ₛ msg) ∗
       stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       Tables ∗
       memRegion (s.sp + 208#64) 4288 ∗
       memRegion (s.sp + 184#64) 24 ∗
       (msgp ↦ₛ msg) ∗
       HeapAt off0 ∗
       stackFrameAt s.sp skbFrame ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (do_digits hmc s sigp msgp msg len off0 tree kp hm hoff
    (memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       Tables ∗ memRegion (s.sp + 208#64) 4288 ∗ F) target post hpc hrun hal lr x0 x1 x19 x22 x21 x26 ?_)
  · frame_perm
  intro t capF pOff off tp tr ta ts tv t19 t22 t21 t26 h1 h2 h3 h4
  refine Harness.Sha2.Sched.pre_eq ?_ (zeroing hms t sigp len tree kp
    (memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       Tables ∗ ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
       ((s.sp + 192#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
       ((s.sp + 200#64) ↦₆₄ 35#64) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + 140)) (off - (pOff + 140)) ∗
       HeapAt off ∗
       ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       (msgp ↦ₛ msg) ∗
       stackFrameAt s.sp skbFrame ∗ F) target post tp tr ta t19 t22 t21 t26 ?_)
  · rw [ts];frame_perm
  intro u up ur ua us uv u19 u22 u21 u26
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (ready u sigp len tree kp hL
    (((s.sp + 208#64) ↦ₛ List.replicate 4288 0#8) ∗ ((s.sp + 184#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
       ((s.sp + 192#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
       ((s.sp + 200#64) ↦₆₄ 35#64) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + 140)) (off - (pOff + 140)) ∗
       HeapAt off ∗
       ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       (msgp ↦ₛ msg) ∗
       stackFrameAt s.sp skbFrame ∗ F) target post up ur ua u19 u22 u21 u26 ?_)
  · rw [us];frame_perm
  intro v vp vr va vs vv rv
  rw [us] at vs ⊢
  exact next v capF pOff off vp vr va vs (vv.trans (uv.trans tv)) rv h1 h2 h3 h4

end Harness.Sha2.Xpk16
