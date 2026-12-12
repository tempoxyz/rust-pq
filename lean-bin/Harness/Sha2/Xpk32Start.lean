import Harness.Sha2.Xpk32Init
import Harness.Sha2.Xpk32Reconstruct
import Harness.Perm
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc
arm64_proof_prelude

theorem prepare (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (sigp msgp : BitVec 64) (msg : List (BitVec 8))
    (len off0 : Nat) (tree : BitVec 64) (kp : BitVec 32)
    (hm : msg.length = 32) (hoff : off0 + 1800 ≤ 0x1000000) (hL : len < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22600c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (lr : s.readReg64 .lr = 0x227420#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 312#64))
    (x1 : s.readReg64 (.gpr 1#5) = msgp)
    (x24 : s.readReg64 (.gpr 24#5) = tree)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (kp))
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len)
    (x26 : s.readReg64 (.gpr 26#5) = sigp)
    (next : ∀ (t : State) (capF pOff off : Nat), t.pc = 0x2274bc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Regs t sigp len tree kp 0 →
      off0 ≤ pOff → pOff + 268 ≤ off → off ≤ 0x1000000 → off ≤ off0 + 1800 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       ((s.sp + 112#64) ↦₆₄ sigp) ∗
       ((s.sp + 120#64) ↦₆₄ tree) ∗
       ((s.sp + 136#64) ↦₃₂ kp) ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 8 16))) ∗
       ((s.sp + 152#64) ↦₆₄ 0#64) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 16 16))) ∗
       ((s.sp + 168#64) ↦₆₄ 0#64) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (((be32 kp).extractLsb' 24 16))) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       ((s.sp + 192#64) ↦₆₄ (((be32 kp).extractLsb' 24 16) ++ ((be32 kp).extractLsb' 16 16) ++ ((be32 kp).extractLsb' 8 16) ++ ((be32 kp).extractLsb' 0 16))) ∗
       ((s.sp + 200#64) ↦₆₄ 0#64) ∗
       ((s.sp + 208#64) ↦₆₄ (rev64 tree >>> 8)) ∗
       ((s.sp + 216#64) ↦₆₄ (rev64 tree >>> 16)) ∗
       ((s.sp + 224#64) ↦₆₄ (rev64 tree >>> 24)) ∗
       ((s.sp + 232#64) ↦₆₄ (rev64 tree >>> 32)) ∗
       ((s.sp + 240#64) ↦₆₄ (rev64 tree >>> 40)) ∗
       ((s.sp + 248#64) ↦₆₄ (rev64 tree >>> 48)) ∗
       ((s.sp + 256#64) ↦₆₄ (rev64 tree >>> 56)) ∗
       ((s.sp + 264#64) ↦₆₄ rev64 tree) ∗
       Tables ∗
       ((s.sp + 336#64) ↦ₛ List.replicate 4288 0#8) ∗
       ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
       ((s.sp + 320#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
       ((s.sp + 328#64) ↦₆₄ 67#64) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + 268)) (off - (pOff + 268)) ∗
       HeapAt off ∗
       ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       (msgp ↦ₛ msg) ∗
       stackFrameAt s.sp skbFrame ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 192#64) 8 ∗
       memRegion (s.sp + 200#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       Tables ∗
       memRegion (s.sp + 336#64) 4288 ∗
       memRegion (s.sp + 312#64) 24 ∗
       (msgp ↦ₛ msg) ∗
       HeapAt off0 ∗
       stackFrameAt s.sp skbFrame ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (do_digits hmc s sigp msgp msg len off0 tree kp hm hoff
    (memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 192#64) 8 ∗
       memRegion (s.sp + 200#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       Tables ∗ memRegion (s.sp + 336#64) 4288 ∗ F) target post hpc hrun hal lr x0 x1 x24 x21 x22 x26 ?_)
  · frame_perm
  intro t capF pOff off tp tr ta ts tv t24 t21 t22 t26 h1 h2 h3 h4
  refine Harness.Sha2.Sched.pre_eq ?_ (zeroing hms t sigp len tree kp
    (memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 192#64) 8 ∗
       memRegion (s.sp + 200#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       Tables ∗ ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
       ((s.sp + 320#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
       ((s.sp + 328#64) ↦₆₄ 67#64) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + 268)) (off - (pOff + 268)) ∗
       HeapAt off ∗
       ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       (msgp ↦ₛ msg) ∗
       stackFrameAt s.sp skbFrame ∗ F) target post tp tr ta t24 t21 t22 t26 ?_)
  · rw [ts];frame_perm
  intro u up ur ua us uv u24 u21 u22 u26 u19
  rw [ts] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (ready u sigp len tree kp hL
    (((s.sp + 336#64) ↦ₛ List.replicate 4288 0#8) ∗ ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
       ((s.sp + 320#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
       ((s.sp + 328#64) ↦₆₄ 67#64) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + 268)) (off - (pOff + 268)) ∗
       HeapAt off ∗
       ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ Harness.Shake.WDig.enc (digits msg)) ∗
       (msgp ↦ₛ msg) ∗
       stackFrameAt s.sp skbFrame ∗ F) target post up ur ua u24 u21 u22 u26 u19 ?_)
  · rw [us];frame_perm
  intro v vp vr va vs vv rv
  rw [us] at vs ⊢
  exact next v capF pOff off vp vr va vs (vv.trans (uv.trans tv)) rv h1 h2 h3 h4

end Harness.Sha2.Xpk32
