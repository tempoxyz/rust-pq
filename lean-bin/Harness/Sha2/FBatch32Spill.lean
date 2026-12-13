import Harness.Sha2.FBatch32Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch32Levels
import Harness.Sha2.Fpk32View
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg32 Harness.Sha2.ThashVals16
arm64_proof_prelude

namespace Reduce

open Harness.Sha2.Fpk32 (Parts parts_of thirdWord middleWord lastWord hiHeight)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 26000000 in
theorem gate (s : State) (d : Info) (z : Nat) (hz : z ≤ 7)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2297bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2^z))
    (x22 : s.readReg64 (.gpr 22#5) = d.seed)
    (x25 : s.readReg64 (.gpr 25#5) = 3#64)
    (next : ∀ t : State, t.pc = (if z = 0 then 0x229e18#64 else 0x2297c4#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2^z) →
      t.readReg64 (.gpr 22#5) = d.seed →
      t.readReg64 (.gpr 25#5) = 3#64 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 z) ∗ F) post := by
  have hcode := fBatch32_hasCode
  have test : BitVec.setWidth 64 (BitVec.ofNat 32 z) = 0#64 ↔ z = 0 := by
    simp only [← BitVec.toNat_inj,BitVec.toNat_setWidth,BitVec.toNat_ofNat]; omega
  wp_sym_steps 2
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm,test]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm,x21]
  · simp [wp_norm,x22]
  · simp [wp_norm,x25]
  · simp [wp_norm]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 38000000 in
theorem entrySlots (s : State) (d : Info) (z : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2297c4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2^z))
    (x22 : s.readReg64 (.gpr 22#5) = d.seed)
    (x25 : s.readReg64 (.gpr 25#5) = 3#64)
    (next : ∀ (t : State) (w0 w1 : BitVec 64), t.pc = 0x229864#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Height t d (2^z) →
      calleeSavedVRegs t = calleeSavedVRegs s → w0 = firstWord d → w1 = prefixWord d →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ w1) ∗
       ((s.sp + 112#64) ↦₆₄ (iv d).2.1) ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       (d.seed ↦ₛ enc64 (seedSt512 d.pk)) ∗
       ((s.sp + 52#64) ↦₃₂ 1#32) ∗
       ((s.sp + 56#64) ↦₆₄ w0) ∗
       ((s.sp + 64#64) ↦₆₄ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 72#64) ↦₆₄ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 80#64) ↦₆₄ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 88#64) ↦₆₄ (iv d).2.2.2.2.1) ∗
       ((s.sp + 96#64) ↦₆₄ (iv d).2.2.2.1) ∗
       ((s.sp + 104#64) ↦₆₄ (iv d).2.2.1) ∗
       ((s.sp + 120#64) ↦₆₄ (iv d).1) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       ((s.sp + 112#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       (d.seed ↦ₛ enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 52#64) 4 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗ F) post := by
  have hcode := fBatch32_hasCode
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z120 => ?_
  refine SepWP.exists_elim fun z104 => ?_
  refine SepWP.exists_elim fun z96 => ?_
  refine SepWP.exists_elim fun z88 => ?_
  refine SepWP.exists_elim fun z80 => ?_
  refine SepWP.exists_elim fun z72 => ?_
  refine SepWP.exists_elim fun z64 => ?_
  refine SepWP.exists_elim fun z56 => ?_
  refine SepWP.exists_elim fun z52 => ?_
  simp only [seed_iv d,C512.st8,sepConj_assoc] at next ⊢
  wp_sym_steps 34
  refine next _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm] <;> first | assumption | rfl
  · simp [wp_norm]
  · clear hcode next hpc hrun hal x21 x22 x25
    unfold firstWord rev64
    bv_slice
  · clear hcode next hpc hrun hal x21 x22 x25
    unfold prefixWord rev64 be32
    bv_slice

theorem spill (s : State) (d : Info) (z : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2297c4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (2^z))
    (x22 : s.readReg64 (.gpr 22#5) = d.seed)
    (x25 : s.readReg64 (.gpr 25#5) = 3#64)
    (next : ∀ t : State, t.pc = 0x229864#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → Height t d (2^z) → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ prefixWord d) ∗
       ((s.sp + 52#64) ↦₃₂ 1#32) ∗
       ((s.sp + 56#64) ↦₆₄ firstWord d) ∗
       ((s.sp + 64#64) ↦₆₄ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 72#64) ↦₆₄ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 80#64) ↦₆₄ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 88#64) ↦₆₄ (iv d).2.2.2.2.1) ∗
       ((s.sp + 96#64) ↦₆₄ (iv d).2.2.2.1) ∗
       ((s.sp + 104#64) ↦₆₄ (iv d).2.2.1) ∗
       ((s.sp + 112#64) ↦₆₄ (iv d).2.1) ∗
       ((s.sp + 120#64) ↦₆₄ (iv d).1) ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       (d.seed ↦ₛ enc64 (seedSt512 d.pk)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ rev64 d.tree >>> 56) ∗
       ((s.sp + 112#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 160#64) ↦₃₂ be32 d.kp) ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 16)) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.setWidth 64 (be32 d.kp >>> 24)) ∗
       ((s.sp + 184#64) ↦₆₄ 0#64) ∗
       (d.seed ↦ₛ enc64 (seedSt512 d.pk)) ∗
       memRegion (s.sp + 52#64) 4 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗ F) post := by
  refine entrySlots s d z F target post hpc hrun hal x21 x22 x25 ?_
  intro t w0 w1 tp tr ta ts rt ct e0 e1
  subst w0 w1
  refine C512.pre_eq ?_ (next t tp tr ta ts rt ct)
  frame_perm

end Reduce

end Harness.Sha2.FBatch32
