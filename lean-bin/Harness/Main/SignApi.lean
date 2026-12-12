/-
The public signing wrapper calls the real context builder. Track the returned
allocation, the live input and the saved link register through its tail call.
-/
import Harness.Main.SignSteps
import Harness.Main.Verify128f

open Arm64 ProofLib KeccakBin.Round Harness.Alloc Harness.Shake

namespace Harness.Main.Sign

arm64_proof_prelude

theorem frame (extra : Nat) (hbound : extra ≤ 262144) (T : BitVec 64) :
    stackFrameAt T (48 + (224 + extra)) =
    (memRegion (T - 48#64) 8 ∗ memRegion (T - 48#64 + 8#64) 24 ∗
     memRegion (T - 48#64 + 32#64) 8 ∗ memRegion (T - 48#64 + 40#64) 8 ∗
     stackFrameAt (T - 48#64) 224 ∗ stackFrameAt (T - 48#64 - 224#64) extra) := by
  rw [stackFrameAt_split T 48 (224 + extra), stackFrameAt_eq_memRegion T 48 (by decide),
    stackFrameAt_split (T - BitVec.ofNat 64 48) 224 extra,
    memRegion_split (T - 48#64) 8 40 (by decide),
    memRegion_split (T - 48#64 + 8#64) 24 16 (by decide)]
  simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (T - 48#64 + 32#64) 8 8 (by decide)]
  simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]

theorem popFrame (extra : Nat) (hbound : extra ≤ 262144) (T cap pm ml lr saved : BitVec 64) (F : SepProp) :
    (memRegion T 8 ∗ ((T + 8#64) ↦₆₄ cap) ∗ ((T + 16#64) ↦₆₄ pm) ∗
     ((T + 24#64) ↦₆₄ ml) ∗ ((T + 32#64) ↦₆₄ lr) ∗ ((T + 40#64) ↦₆₄ saved) ∗
     stackFrameAt T 224 ∗ stackFrameAt (T - 224#64) extra ∗ F) ⊢
      stackFrameAt (T + 48#64) (48 + (224 + extra)) ∗ F := by
  rw [frame extra hbound, BitVec.add_sub_cancel,
    memRegion_split (T + 8#64) 8 16 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (T + 16#64) 8 8 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  refine sepConj_mono_right (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono_left (pointsTo64_entails_memRegion _ _))))))

set_option maxHeartbeats 16000000 in
theorem context (g : Family) (f : Form) (extra : Nat) (hbound : extra ≤ 262144) (s : State) (msg ctx : List (BitVec 8))
    (hctx : ctx.length < 256) (hm : msg.length < 0x100000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = apiEntry g f) (hrun : s.status = .Running) (hal : s.sp.toNat % 16 = 0)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp)
    (hx1 : s.readReg64 (.gpr 1#5) = ctxAddr f + BitVec.ofNat 64 ctx.length)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 ctx.length)
    (hx30 : s.readReg64 (.gpr 30#5) = afterSign g f)
    (hnext : ∀ (sf : State) (pm : BitVec 64) (off : Nat) (Rest : SepProp),
      off ≤ wcBudget ctx.length msg.length →
      sf.pc = coreEntry g f → sf.status = .Running → sf.sp = s.sp →
      sf.readReg64 (.gpr 0#5) = sf.sp → sf.readReg64 (.gpr 1#5) = paramAddr f →
      sf.readReg64 (.gpr 2#5) = pm → sf.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (wcBytes msg ctx).length →
      sf.readReg64 (.gpr 30#5) = afterSign g f → sf.trace = s.trace →
      SepWP Harness.Text.mainProg target sf
        (stackFrameAt sf.sp (48 + (224 + extra)) ∗ (pm ↦ₛ wcBytes msg ctx) ∗ HeapAt off ∗ Rest ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      (stackFrameAt s.sp (48 + (224 + extra)) ∗ ((ctxAddr f + BitVec.ofNat 64 ctx.length) ↦ₛ msg) ∗
        (ctxAddr f ↦ₛ ctx) ∗ HeapAt 0 ∗ F) post := by
  have ha : s.spAligned = true := by
    have h := aligned_of s.sp 0#64 hal rfl
    rwa [BitVec.sub_zero] at h
  rw [frame extra hbound]
  refine sepWP_of_pre_eq (P' := memRegion (s.sp - 48#64 + 32#64) 8 ∗
    memRegion (s.sp - 48#64 + 40#64) 8 ∗ (memRegion (s.sp - 48#64) 8 ∗
    memRegion (s.sp - 48#64 + 8#64) 24 ∗ stackFrameAt (s.sp - 48#64) 224 ∗
    stackFrameAt (s.sp - 48#64 - 224#64) extra ∗
    ((ctxAddr f + BitVec.ofNat 64 ctx.length) ↦ₛ msg) ∗ (ctxAddr f ↦ₛ ctx) ∗ HeapAt 0 ∗ F))
    (by ac_rfl) ?_
  refine apiHead g f s _ _ _ _ _ _ hpc hrun ha hx0 hx1 hx2 hx3 hx30 ?_
  intro s1 pc1 run1 sp1 r0 r1 r2 r3 r4 r19 r30 tr1
  have ha1 : s1.spAligned = true := by
    simp only [State.spAligned, sp1]; exact aligned_of _ _ hal rfl
  rw [← sp1]
  generalize hF : (((s1.sp + 32#64) ↦₆₄ afterSign g f) ∗
    ((s1.sp + 40#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗ memRegion s1.sp 8 ∗
    stackFrameAt (s1.sp - 224#64) extra ∗ F) = G
  refine sepWP_of_pre_eq (P' := memRegion (s1.sp + 8#64) 24 ∗
    ((ctxAddr f + BitVec.ofNat 64 ctx.length) ↦ₛ msg) ∗ (ctxAddr f ↦ₛ ctx) ∗
    HeapAt 0 ∗ stackFrameAt s1.sp 224 ∗ G) (by rw [← hF]; ac_rfl) ?_
  refine call_textProg_frame wc_full
    (x := (s1.sp + 8#64, ctxAddr f + BitVec.ofNat 64 ctx.length, ctxAddr f, msg, ctx, 0))
    (F := G) pc1 run1 ha1 r30 ?_ ?_ ?_ ?_ ?_
  · intro R h
    simp only [withContextSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨r0, r1, r2, r3, r4, hctx, by omega, by decide, by unfold wcBudget; omega⟩,
      by simpa only [sepConj_assoc] using h⟩
  · intro R' sf _ h
    simp only [withContextSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [withContextSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' sf _ h
    simp only [withContextSpec, satisfies_pure_sepConj] at h
    exact h.1
  intro s2 pc2 run2 sp2 cs2 tr2
  simp only [withContextSpec, sepExists_sepConj_left]
  refine SepWP.exists_elim fun cap => SepWP.exists_elim fun ptr => SepWP.exists_elim fun off => ?_
  rw [sepConj_assoc]
  refine SepWP.pure_elim fun h => ?_
  rw [← hF, ← sp2]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let pm := 0x244638#64 + BitVec.ofNat 64 ptr
  let ml := BitVec.ofNat 64 (2 + ctx.length + msg.length)
  let Rest := memRegion (0x244638#64 + BitVec.ofNat 64 0) (ptr - 0) ∗
    memRegion (0x244638#64 + BitVec.ofNat 64 (ptr + (2 + ctx.length + msg.length)))
      (off - (ptr + (2 + ctx.length + msg.length))) ∗
    ((ctxAddr f + BitVec.ofNat 64 ctx.length) ↦ₛ msg) ∗ (ctxAddr f ↦ₛ ctx)
  have ha2 : s2.spAligned = true := by unfold State.spAligned at *; rwa [sp2]
  have h19 : s2.readReg64 (.gpr 19#5) = s2.sp + 48#64 := by
    rw [cs2.1, r19, sp2, sp1, BitVec.sub_add_cancel]
  refine sepWP_of_pre_eq ?_ (apiTail g f s2 pm ml (s.readReg64 (.gpr 19#5))
    (memRegion s2.sp 8 ∗ ((s2.sp + 8#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ stackFrameAt s2.sp 224 ∗
      stackFrameAt (s2.sp - 224#64) extra ∗ (pm ↦ₛ wcBytes msg ctx) ∗ HeapAt off ∗ Rest ∗ F)
    _ _ pc2 run2 ha2 h19 ?_)
  · simp only [pm, ml, Rest, BitVec.reduceAdd]
    ac_rfl
  intro sf pcf runf spf x0 x1 x2 x3 x30 trf
  refine SepWP.weaken_pre (Entails.trans (Entails.of_eq ?_)
    (popFrame extra hbound s2.sp (BitVec.ofNat 64 cap) pm ml (afterSign g f) (s.readReg64 (.gpr 19#5))
      ((pm ↦ₛ wcBytes msg ctx) ∗ HeapAt off ∗ Rest ∗ F))) ?_
  · ac_rfl
  rw [← spf]
  exact hnext sf pm off Rest (by simpa using h.2.2.2) pcf runf
    (by rw [spf, sp2, sp1, BitVec.sub_add_cancel]) x0 x1 x2
    (by rw [x3, wcBytes_length]) x30 (trf.trans (tr2.trans tr1))

end Harness.Main.Sign
