import Harness.Sha2.Xpk16Init
import Harness.Sha2.Xpk16Reconstruct
import Harness.Perm
import Harness.Sha2.Xpk16Start
import Harness.Sha2.Xpk16Front
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk16
open Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem through_wots (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (out seed msgp sigp : BitVec 64) (hp off0 : Nat)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (pk sig msg : List (BitVec 8)) (hs : 560 ≤ sig.length) (hm : msg.length = 16)
    (hL : sig.length < 2^32) (hoff : off0 + 1200 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218d00#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x0 : s.readReg64 (.gpr 0#5) = out)
    (x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 hp)
    (x2 : (s.readReg64 (.gpr 2#5)).truncate 32 = kp)
    (x3 : s.readReg64 (.gpr 3#5) = sigp)
    (x4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 sig.length)
    (x5 : s.readReg64 (.gpr 5#5) = msgp)
    (x6 : s.readReg64 (.gpr 6#5) = seed)
    (x7 : s.readReg64 (.gpr 7#5) = tree)
    (next : ∀ (t : State) (off : Nat), t.pc = 0x218f40#64 → t.status = .Running → t.spAligned = true → t.sp = (s.sp - 4624#64) → calleeSavedVRegs t = calleeSavedVRegs s →
      t.readReg64 (.gpr 21#5) = tree →
      t.readReg64 (.gpr 22#5) = BitVec.setWidth 64 kp →
      t.readReg64 (.gpr 27#5) = seed →
      off0 ≤ off → off ≤ 0x1000000 → off ≤ off0 + 1200 →
      SepWP Harness.Text.textProg target t
      (Live (s.sp - 4624#64) out seed sigp sig.length hp layer tree kp (node pk layer tree kp sig msg) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗
       HeapAt off ∗
       (sigp ↦ₛ sig) ∗
       (msgp ↦ₛ msg) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       stackFrameAt (s.sp - 4624#64) skbFrame ∗
       (s.sp ↦₃₂ layer) ∗
       Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((sigp ↦ₛ sig) ∗
       (msgp ↦ₛ msg) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       (s.sp ↦₃₂ layer) ∗
       HeapAt off0 ∗
       stackFrameAt s.sp 9936 ∗ F) post := by
  rw [stack_layout,local_frame]
  refine Harness.Sha2.Sched.pre_eq ?_ (enter s out seed msgp sigp sig.length hp layer tree kp
    ((sigp ↦ₛ sig) ∗
       (msgp ↦ₛ msg) ∗
       ((seed + 64#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       HeapAt off0 ∗
       stackFrameAt (s.sp - 4624#64) skbFrame ∗
       memRegion (s.sp - 4624#64) 16 ∗
       memRegion ((s.sp - 4624#64) + 40#64) 4 ∗
       memRegion ((s.sp - 4624#64) + 144#64) 8 ∗
       memRegion ((s.sp - 4624#64) + 160#64) 4 ∗
       memRegion ((s.sp - 4624#64) + 4524#64) 4 ∗
       memRegion ((s.sp - 4624#64) + 16#64) 8 ∗
       memRegion ((s.sp - 4624#64) + 24#64) 8 ∗
       memRegion ((s.sp - 4624#64) + 56#64) 8 ∗
       memRegion ((s.sp - 4624#64) + 64#64) 8 ∗
       memRegion ((s.sp - 4624#64) + 72#64) 8 ∗
       memRegion ((s.sp - 4624#64) + 80#64) 8 ∗
       memRegion ((s.sp - 4624#64) + 88#64) 8 ∗
       memRegion ((s.sp - 4624#64) + 96#64) 8 ∗
       memRegion ((s.sp - 4624#64) + 104#64) 8 ∗
       memRegion ((s.sp - 4624#64) + 112#64) 8 ∗
       memRegion ((s.sp - 4624#64) + 120#64) 8 ∗
       memRegion ((s.sp - 4624#64) + 128#64) 8 ∗
       memRegion ((s.sp - 4624#64) + 136#64) 8 ∗
       memRegion ((s.sp - 4624#64) + 152#64) 8 ∗
       memRegion ((s.sp - 4624#64) + 4496#64) 28 ∗
       memRegion ((s.sp - 4624#64) + 168#64) 16 ∗
       memRegion ((s.sp - 4624#64) + 184#64) 24 ∗ F) target post hpc hrun hal x0 x1 x2 x3 x4 x5 x6 x7 ?_)
  · frame_perm
  intro t tp tr ta ts tv tl t0 t1 t19 t22 t21 t26
  rw [← ts] at t0
  refine Harness.Sha2.Sched.pre_eq ?_ (reconstruct_node hmc hms t out seed msgp sigp hp off0 layer tree kp
    pk sig msg hs hm hL hoff
    ((s.sp ↦₃₂ layer) ∗ Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) ∗ F) target post tp tr ta tl t0 t1 t19 t22 t21 t26 ?_)
  · rw [ts];frame_perm
  intro u off up ur ua us uv u21 u22 u27 a b d
  rw [ts] at us ⊢
  exact next u off up ur ua us (uv.trans tv) u21 u22 u27 a b d

end Harness.Sha2.Xpk16
