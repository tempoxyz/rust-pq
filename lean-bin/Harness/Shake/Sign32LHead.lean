/- The layer begins by expanding the root into WOTS+ digits and allocating the output vector. -/
import Harness.Shake.Sign32WLoop
import Harness.Shake.Xpk32Pro
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

abbrev KLA : List (BitVec 5) := [19#5, 20#5, 22#5, 23#5, 24#5, 25#5]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem lhead (hwd : subroutine_ok Harness.Text.textProg 0x22600c#64 WDig32.wdig32Spec)
    (s : State) (root : List (BitVec 8)) (hroot : root.length = 32) (off0 : Nat)
    (hoff : off0 + 1800 ≤ 0x1000000) (z0 z1 z2 z3 z4 z5 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22fe8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (L : Nat) (hL : L < 2 ^ 32)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 512#64)
    (hx20 : s.readReg64 (.gpr 20#5) = s.sp + 448#64)
    (hx22 : s.readReg64 (.gpr 22#5) = s.sp + 928#64)
    (hxcp : s.readReg64 (.gpr 25#5) = s.sp + 720#64)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 L)
    (hx27 : s.readReg64 (.gpr 27#5) = 1#64)
    (hnext : ∀ (s' : State) (capF pOff off : Nat),
      off0 ≤ pOff → pOff + 268 ≤ off → off ≤ 0x1000000 → off ≤ off0 + 1800 →
      s'.pc = 0x22fec8#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → WRegs s' L 0 0 →
      KeepRegsV KLA s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 408#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗ ((s.sp + 416#64) ↦₆₄ 67#64) ∗
         ((s.sp + 424#64) ↦₆₄ 0#64) ∗ ((s.sp + 432#64) ↦₆₄ 1#64) ∗
         ((s.sp + 440#64) ↦₆₄ 0#64) ∗ ((s.sp + 88#64) ↦₆₄ 67#64) ∗
         ((s.sp + 96#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗ ((s.sp + 72#64) ↦₆₄ 1#64) ∗
         (((s.sp + 400#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
          memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
          ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ WDig.enc (WDig32.wdig root)) ∗
          memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + 268)) (off - (pOff + 268)) ∗
          HeapAt off ∗ ((s.sp + 368#64) ↦ₛ root) ∗ stackFrameAt s.sp 224 ∗ F)) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 400#64) 24 ∗ ((s.sp + 368#64) ↦ₛ root) ∗ HeapAt off0 ∗
       stackFrameAt s.sp 224 ∗
       (((s.sp + 424#64) ↦₆₄ z0) ∗ ((s.sp + 432#64) ↦₆₄ z1) ∗
        ((s.sp + 440#64) ↦₆₄ z2) ∗ ((s.sp + 88#64) ↦₆₄ z3) ∗
        ((s.sp + 96#64) ↦₆₄ z4) ∗ ((s.sp + 72#64) ↦₆₄ z5) ∗ F)) post := by
  have hcode := sign32_hasCode
  wp_sym_steps 3
  refine sepWP_of_pre_eq ?_ (Xpk32.call_wdig32 hwd _ (s.sp + 400#64) (s.sp + 368#64)
    root off0 hroot hoff
    (((s.sp + 424#64) ↦₆₄ z0) ∗ ((s.sp + 432#64) ↦₆₄ z1) ∗
     ((s.sp + 440#64) ↦₆₄ z2) ∗ ((s.sp + 88#64) ↦₆₄ z3) ∗
     ((s.sp + 96#64) ↦₆₄ z4) ∗ ((s.sp + 72#64) ↦₆₄ z5) ∗ F)
    0x22fe98#64 target post (by simp [wp_norm]) (by simp [wp_norm,hrun])
    (by unfold State.spAligned at *;simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm]
  intro sf pcf runf alf spf kf capF pOff off h1 h2 h3 h4
  obtain ⟨c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,cfp,cv⟩ := kf
  simp only [wp_norm, hx28, tr32, s64 L hL, hx27] at spf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  simp only [wp_norm, BitVec.add_assoc, BitVec.reduceAdd]
  rw [← spf]
  wp_sym_steps 6
  have hz : ((67#64 : BitVec 64) == 0#64) = false := by decide
  try simp only [hz, Bool.false_eq_true, ite_false]
  wp_sym_steps 6
  refine sepWP_of_pre_eq ?_ (hnext _ capF pOff off h1 h2 h3 h4 (by simp [wp_norm])
    (by simp [wp_norm,runf]) (by unfold State.spAligned at *;simpa [wp_norm] using alf)
    (by simp [wp_norm,spf]) ?_ ⟨fun r hr => ?_,trivial,?_⟩)
  · rw [spf]
    simp only [wp_norm, c27, HeapAt]
    all_goals frame_perm
  · simp [WRegs, wp_norm, c19,c20,c22,c25,c26,c28,cfp,hx19,hx20,hx22,hxcp,hx28,spf,tr32,s64 L hL]
  · simp only [KLA, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm,c19,c20,c22,c23,c24,c25,cfp]
  · simp [wp_norm, cv]

end Harness.Shake.Sign32
