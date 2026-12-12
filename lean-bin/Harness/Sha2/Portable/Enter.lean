import Harness.Sha2.Portable.Schedule
import Harness.Sha2.Portable.Round

open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched

namespace Harness.Sha2.Portable
arm64_proof_prelude

def saves (s : State) : List (BitVec 64) :=
  [s.readReg64 .fp, s.readReg64 .lr, s.readReg64 (.gpr 24#5), s.readReg64 (.gpr 23#5),
   s.readReg64 (.gpr 22#5), s.readReg64 (.gpr 21#5), s.readReg64 (.gpr 20#5), s.readReg64 (.gpr 19#5)]

abbrev upper : List (BitVec 5) := [25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- Save eight registers, discharge the length guard and marshal the Rust call. -/
theorem enter (s : State) (state data out : BitVec 64) (off len : Nat)
    (hoff : off + 64 ≤ len) (hlen : len < 2 ^ 64)
    (old : List (BitVec 64)) (ho : old.length = 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x234638#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = state) (hx1 : s.readReg64 (.gpr 1#5) = data)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 len)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 off)
    (hx8 : s.readReg64 (.gpr 8#5) = out)
    (hnext : ∀ t : State, t.pc = 0x2347b0#64 → t.status = .Running → t.spAligned = true →
      t.sp = s.sp - 320#64 → t.readReg64 .lr = 0x234678#64 →
      t.readReg64 (.gpr 0#5) = data → t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 len →
      t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 off → t.readReg64 (.gpr 8#5) = s.sp - 320#64 →
      t.readReg64 (.gpr 19#5) = out → t.readReg64 (.gpr 20#5) = state →
      t.readReg64 (.gpr 21#5) = s.sp - 320#64 → KeepRegs upper s t →
      SepWP Harness.Text.textProg target t
        (((s.sp - 320#64 + 256#64) ↦₆₄* saves s) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 320#64 + 256#64) ↦₆₄* old) ∗ F) post := by
  have hcode := compress_hasCode
  have u64 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 64#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ :
      ∃ a b c d e f g h, old = [a,b,c,d,e,f,g,h] := by
    match old, ho with
    | [a,b,c,d,e,f,g,h], _ => exact ⟨a,b,c,d,e,f,g,h,rfl⟩
  simp only [saves, pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc,
    BitVec.reduceAdd, sepConj_emp, sepConj_assoc] at hnext ⊢
  wp_sym_steps 16
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

/-- Frame rule applied to the actual BL target: no schedule hypothesis. -/
theorem call_schedule (s : State) (out data : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (hoff : off + 64 ≤ bs.length) (hlen : bs.length < 2 ^ 64)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2347b0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret)
    (hx0 : s.readReg64 (.gpr 0#5) = data)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 bs.length)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 off)
    (hx8 : s.readReg64 (.gpr 8#5) = out)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦ₛ enc32 (Spec.SHA256.schedule ((bs.drop off).take 64))) ∗ (data ↦ₛ bs) ∗
         stackFrameAt s.sp 272 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 256 ∗ (data ↦ₛ bs) ∗ stackFrameAt s.sp 272 ∗ F) post := by
  refine SepWP.call_subroutine_frame schedule_ok (x := (out, data, bs, off)) (F := F)
    hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [scheduleSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx8, hoff, hlen⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [scheduleSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [scheduleSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [scheduleSpec, sepConj_assoc]

/-- The input state, kept live for feed-forward. -/
def initial (s : State) (a b c d e f g h : BitVec 32) : Prop :=
  s.readReg64 (.gpr 12#5) = BitVec.setWidth 64 a ∧
  s.readReg64 (.gpr 14#5) = BitVec.setWidth 64 b ∧
  s.readReg64 (.gpr 8#5) = BitVec.setWidth 64 c ∧
  s.readReg64 (.gpr 9#5) = BitVec.setWidth 64 d ∧
  s.readReg64 (.gpr 10#5) = BitVec.setWidth 64 e ∧
  s.readReg64 (.gpr 11#5) = BitVec.setWidth 64 f ∧
  s.readReg64 (.gpr 16#5) = BitVec.setWidth 64 g ∧
  s.readReg64 (.gpr 15#5) = BitVec.setWidth 64 h

theorem stateCells (p : BitVec 64) (ws : List (BitVec 32)) :
    (p ↦ₛ enc32 ws) = cellsO p 0 (ws.map some) := by
  rw [cellsO_enc32]; simp

abbrev live : List (BitVec 5) := [19#5, 21#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
theorem load_state (s : State) (p : BitVec 64) (a b c d e f g h : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x234678#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hp : s.readReg64 (.gpr 20#5) = p)
    (hnext : ∀ t : State, t.pc = 0x2346b4#64 → t.status = .Running → t.spAligned = true →
      t.sp = s.sp → t.readReg64 (.gpr 3#5) = 0x234ab8#64 →
      t.readReg64 (.gpr 13#5) = 0#64 → Working t (a,b,c,d,e,f,g,h) →
      initial t a b c d e f g h → KeepRegs live s t →
      SepWP Harness.Text.textProg target t ((p ↦ₛ enc32 [a,b,c,d,e,f,g,h]) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((p ↦ₛ enc32 [a,b,c,d,e,f,g,h]) ∗ F) post := by
  have hcode := compress_hasCode
  simp only [stateCells, List.map_cons, List.map_nil, cellsO, sepConj_emp, sepConj_assoc,
    Nat.reduceAdd, Nat.reduceMul, BitVec.add_zero] at hnext ⊢
  wp_sym_steps 15
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_ ?_ ?_
  · simp [Working, wp_norm]
  · simp [initial, wp_norm]
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

end Harness.Sha2.Portable
