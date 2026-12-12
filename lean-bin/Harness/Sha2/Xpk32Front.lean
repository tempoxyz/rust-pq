import Harness.Sha2.Xpk32Init
import Harness.Sha2.Xpk32Reconstruct
import Harness.Perm
import Harness.Sha2.Xpk32Start
import Harness.Sha2.Xpk32Space
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc
arm64_proof_prelude

open Harness.Shake.Xmss16 (Saved)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 7000000 in
theorem reconstruct_node (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (out seed msgp sigp : BitVec 64) (hp off0 : Nat)
    (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (pk sig msg : List (BitVec 8)) (hs : 2144 ≤ sig.length) (hm : msg.length = 32)
    (hL : sig.length < 2^32) (hoff : off0 + 1800 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22600c#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (lr : s.readReg64 .lr = 0x227420#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 312#64))
    (x1 : s.readReg64 (.gpr 1#5) = msgp)
    (x24 : s.readReg64 (.gpr 24#5) = tree)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (kp))
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 sig.length)
    (x26 : s.readReg64 (.gpr 26#5) = sigp)
    (next : ∀ (t : State) (off : Nat), t.pc = 0x227610#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      off0 ≤ off → off ≤ 0x1000000 → off ≤ off0 + 1800 →
      SepWP Harness.Text.textProg target t
      (Live s.sp out seed sigp sig.length hp layer tree kp (node pk layer tree kp sig msg) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗
       HeapAt off ∗
       (sigp ↦ₛ sig) ∗
       (msgp ↦ₛ msg) ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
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
       stackFrameAt s.sp skbFrame ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       ((s.sp + 128#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
       ((s.sp + 276#64) ↦₃₂ layer) ∗
       memRegion s.sp 16 ∗
       memRegion (s.sp + 32#64) 72 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 272#64) 4 ∗
       memRegion (s.sp + 4652#64) 36 ∗
       memRegion (s.sp + 4624#64) 28 ∗
       memRegion (s.sp + 280#64) 32 ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗ F) post := by
  refine prepare hmc hms s sigp msgp msg sig.length off0 tree kp hm hoff hL
    (((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 24#64) ↦₆₄ seed) ∗
       ((s.sp + 128#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
       ((s.sp + 276#64) ↦₃₂ layer) ∗
       memRegion s.sp 16 ∗
       memRegion (s.sp + 32#64) 72 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 272#64) 4 ∗
       memRegion (s.sp + 4652#64) 36 ∗
       memRegion (s.sp + 4624#64) 28 ∗
       memRegion (s.sp + 280#64) 32 ∗
       (sigp ↦ₛ sig) ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗ F) target post hpc hrun hal lr x0 x1 x24 x21 x22 x26 ?_
  intro t capF pOff off tp tr ta ts tv tc h1 h2 h3 h4
  refine Harness.Sha2.Sched.pre_eq ?_ (reconstruct hmc hms t seed (0x244638#64 + BitVec.ofNat 64 pOff) sigp layer tree kp
    pk sig msg hs hm hL (memRegion s.sp 16 ∗
       memRegion (s.sp + 32#64) 72 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 272#64) 4 ∗
       memRegion (s.sp + 4652#64) 36 ∗
       (msgp ↦ₛ msg) ∗
       ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
       ((s.sp + 112#64) ↦₆₄ sigp) ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗
       ((s.sp + 128#64) ↦₃₂ BitVec.ofNat 32 hp) ∗
       ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + 268)) (off - (pOff + 268)) ∗
       HeapAt off ∗ F) target post tp tr ta tc ?_)
  · rw [ts]
    simp only [Slots]
    frame_perm
  intro u up ur ua us uv
  rw [ts] at us ⊢
  have hd : (digits msg).length = 67 := Harness.Shake.Xpk32.wdig_length msg hm
  have restore := Harness.Shake.Xpk32.heap_merge (digits msg) hd off0 pOff off h1 h2 h3
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.weaken_pre (sepConj_mono
    (shrink s.sp out seed sigp sig.length hp layer tree kp (node pk layer tree kp sig msg) (0x244638#64 + BitVec.ofNat 64 pOff) capF)
    (sepConj_mono_left (Q := HeapAt off ∗
       (sigp ↦ₛ sig) ∗
       (msgp ↦ₛ msg) ∗
       ((seed + 96#64) ↦ₛ enc32 (seedSt pk)) ∗
       KTab ∗
       (seed ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       stackFrameAt s.sp skbFrame ∗ F) restore)) ?_)
  · simp only [Slots, Used]
    frame_perm
  exact next u off up ur ua us (uv.trans tv)  (by omega) h3 h4

end Harness.Sha2.Xpk32
