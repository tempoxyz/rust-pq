import Harness.Sha2.Portable.Enter
import Harness.Sha2.Sha256FromL1

open Arm64 ProofLib Harness.MemOps Harness.Sha2.Sched

namespace Harness.Sha2.Portable
arm64_proof_prelude

/-- No assumption about the pre-existing bytes of the output buffer. -/
theorem asWords : ∀ (k : Nat) (bs : List (BitVec 8)), bs.length = 4 * k →
    ∃ ws, ws.length = k ∧ bs = enc32 ws
  | 0, bs, h => ⟨[], rfl, by simp at h; simp [h, enc32]⟩
  | k+1, bs, h => by
    obtain ⟨a,b,c,d,rest,rfl⟩ : ∃ a b c d rest, bs = a::b::c::d::rest := by
      match bs with
      | a::b::c::d::rest => exact ⟨a,b,c,d,rest,rfl⟩
      | [] | [_] | [_,_] | [_,_,_] => simp at h <;> omega
    obtain ⟨ws, hws, rfl⟩ := asWords k rest (by simp at h; omega)
    refine ⟨(d ++ c ++ b ++ a) :: ws, by simp [hws], ?_⟩
    simp only [enc32, List.flatMap_cons, unpack32_pack32, List.cons_append, List.nil_append]

theorem initial_keep {s t : State} {a b c d e f g h : BitVec 32}
    (hi : initial s a b c d e f g h) (hk : KeepRegs RK s t) : initial t a b c d e f g h :=
  ⟨(hk.1 12#5 (by decide)).trans hi.1, (hk.1 14#5 (by decide)).trans hi.2.1,
   (hk.1 8#5 (by decide)).trans hi.2.2.1, (hk.1 9#5 (by decide)).trans hi.2.2.2.1,
   (hk.1 10#5 (by decide)).trans hi.2.2.2.2.1, (hk.1 11#5 (by decide)).trans hi.2.2.2.2.2.1,
   (hk.1 16#5 (by decide)).trans hi.2.2.2.2.2.2.1, (hk.1 15#5 (by decide)).trans hi.2.2.2.2.2.2.2⟩

set_option maxHeartbeats 16000000 in
/-- Feed-forward, four W-pair stores, four callee-save restores and RET. -/
theorem leave (s0 s : State) (out : BitVec 64) (a b c d e f g h : BitVec 32)
    (blk old : List (BitVec 8)) (ho : old.length = 32) (r : Spec.SHA256.State)
    (hr : SF256.rounds (Spec.SHA256.schedule blk) (a,b,c,d,e,f,g,h) 64 = r)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x23473c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hout : s.readReg64 (.gpr 19#5) = out)
    (hi : initial s a b c d e f g h) (hw : Working s r)
    (h5 : s.readReg64 (.gpr 5#5) = BitVec.setWidth 64 r.2.1)
    (h2 : s.readReg64 (.gpr 2#5) = BitVec.setWidth 64 r.2.2.2.2.2.1)
    (hk : KeepRegs upper s0 s)
    (hnext : ∀ t : State, t.pc = s0.readReg64 .lr → t.status = .Running →
      t.sp = s.sp + 320#64 → CalleeSavedPreserved s0 t →
      SepWP Harness.Text.textProg target t
        ((out ↦ₛ enc32 (Spec.SHA256.compress [a,b,c,d,e,f,g,h] blk)) ∗
          ((s.sp + 256#64) ↦₆₄* saves s0) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((out ↦ₛ old) ∗ ((s.sp + 256#64) ↦₆₄* saves s0) ∗ F) post := by
  have hcode := compress_hasCode
  obtain ⟨ws, hws, rfl⟩ := asWords 8 old ho
  obtain ⟨y0,y1,y2,y3,y4,y5,y6,y7,rfl⟩ := SF256.list8 ws hws
  rw [SF256.compress_eq a b c d e f g h blk r hr] at hnext
  clear hr
  obtain ⟨h12,h14,h8,h9,h10,h11,h16,h15⟩ := hi
  obtain ⟨h6,h4,h1,h0,h20,h7,h17,h18⟩ := hw
  simp only [saves, pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc,
    BitVec.reduceAdd, sepConj_emp, sepConj_assoc, stateCells, List.map_cons, List.map_nil,
    cellsO, Nat.reduceAdd, Nat.reduceMul, BitVec.add_zero] at hnext ⊢
  wp_sym_steps 18
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun]) (by simp [wp_norm]) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [wp_norm]
  · exact hk.1 25#5 (by decide)
  · exact hk.1 26#5 (by decide)
  · exact hk.1 27#5 (by decide)
  · exact hk.1 28#5 (by decide)
  · exact hk.2.2

end Harness.Sha2.Portable
