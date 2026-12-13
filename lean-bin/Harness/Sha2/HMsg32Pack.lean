import Harness.Sha2.HMsg32Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.SeedCtx32IvCall
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem loadR (s : State) (pr ps : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) (z0 z1 z2 z3 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224248#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = pr)
    (x26 : s.readReg64 (.gpr 26#5) = ps)
    (next : ∀ t : State, t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x224384#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 144#64) →
      t.readReg64 (.gpr 1#5) = ps →
      t.readReg64 (.gpr 2#5) = 32#64 →
      t.readReg64 (.gpr 27#5) = (s.sp + 112#64) →
      KeepRegsV [19#5, 20#5, 22#5, 23#5, 24#5, 25#5] s t →
      ∀ w0 w1 w2 w3 : BitVec 64,
      unpack64 w0 = [b0, b1, b2, b3, b4, b5, b6, b7] →
      unpack64 w1 = [b8, b9, b10, b11, b12, b13, b14, b15] →
      unpack64 w2 = [b16, b17, b18, b19, b20, b21, b22, b23] →
      unpack64 w3 = [b24, b25, b26, b27, b28, b29, b30, b31] →
      SepWP Harness.Text.textProg target t
      ((pr ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗
       ((s.sp + 112#64) ↦₆₄ w0) ∗
       ((s.sp + 120#64) ↦₆₄ w1) ∗
       ((s.sp + 128#64) ↦₆₄ w2) ∗
       ((s.sp + 136#64) ↦₆₄ w3) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((pr ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) ∗
       ((s.sp + 112#64) ↦₆₄ z0) ∗
       ((s.sp + 120#64) ↦₆₄ z1) ∗
       ((s.sp + 128#64) ↦₆₄ z2) ∗
       ((s.sp + 136#64) ↦₆₄ z3) ∗ F) post := by
  have hcode := hMsg32_hasCode
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, sepConj_assoc,
    BitVec.add_assoc, BitVec.reduceAdd] at next ⊢
  wp_sym_steps 79
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r h => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
  · simp; exact SeedCtx32.le_bytes b0 b1 b2 b3 b4 b5 b6 b7
  · simp; exact SeedCtx32.le_bytes b8 b9 b10 b11 b12 b13 b14 b15
  · simp; exact SeedCtx32.le_bytes b16 b17 b18 b19 b20 b21 b22 b23
  · simp; exact SeedCtx32.le_bytes b24 b25 b26 b27 b28 b29 b30 b31

set_option maxHeartbeats 12000000 in
theorem first (s : State) (pr ps : BitVec 64) (r : List (BitVec 8)) (hr : r.length = 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224248#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = pr)
    (x26 : s.readReg64 (.gpr 26#5) = ps)
    (next : ∀ t : State, t.pc = 0x234370#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x224384#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 144#64) →
      t.readReg64 (.gpr 1#5) = ps →
      t.readReg64 (.gpr 2#5) = 32#64 →
      t.readReg64 (.gpr 27#5) = (s.sp + 112#64) →
      KeepRegsV [19#5, 20#5, 22#5, 23#5, 24#5, 25#5] s t →
      SepWP Harness.Text.textProg target t
      ((pr ↦ₛ r) ∗
       ((s.sp + 112#64) ↦ₛ r) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((pr ↦ₛ r) ∗
       memRegion (s.sp + 112#64) 32 ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31, r = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] :=
    match r, hr with
    | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31], _ => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
  rw [memRegion_split' (b := (s.sp + 112#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 120#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 128#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z136 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  refine SepWP.exists_elim fun z120 => ?_
  refine SepWP.exists_elim fun z112 => ?_
  simp only [sepConj_assoc]
  refine loadR s pr ps b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 z112 z120 z128 z136 F target post hpc hrun hal x27 x26 ?_
  intro t tp tr ta ts tl t0 t1 t2 t27 kt w0 w1 w2 w3 hw0 hw1 hw2 hw3
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts tl t0 t1 t2 t27 kt)
  rw [SeedCtx32.as_words (s.sp + 112#64) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 w0 w1 w2 w3 hw0 hw1 hw2 hw3]
  simp only [BitVec.add_assoc,BitVec.reduceAdd,sepConj_assoc]

end Harness.Sha2.HMsg32
