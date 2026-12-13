import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Levels
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.Xpk24Wide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.Forest Harness.Adrs Harness.Sha2.Kg24 Harness.Sha2.ThashVals16
arm64_proof_prelude

def Adr (d : Args) : SepProp :=
  (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp)

set_option maxHeartbeats 36000000 in
theorem spillWords (s : State) (d : Args) (z48 z64 z72 z80 z96 z104 z112 z136 z144 z152 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e294#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x21e32c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Height t d 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      ∀ v0 v1 : BitVec 64, v0 = firstWord d → v1 = prefixWord d →
      SepWP Harness.Text.textProg target t
      (((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       Adr d ∗
       (d.ctx ↦ₛ enc64 (seedSt512 d.pk)) ∗
       ((s.sp + 48#64) ↦₆₄ v1) ∗
       ((s.sp + 64#64) ↦₆₄ v0) ∗
       ((s.sp + 72#64) ↦₆₄ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 80#64) ↦₆₄ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 96#64) ↦₆₄ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 104#64) ↦₆₄ (iv d).2.2.2.2.1) ∗
       ((s.sp + 112#64) ↦₆₄ (iv d).2.2.2.1) ∗
       ((s.sp + 136#64) ↦₆₄ (iv d).2.2.1) ∗
       ((s.sp + 144#64) ↦₆₄ (iv d).2.1) ∗
       ((s.sp + 152#64) ↦₆₄ (iv d).1) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       Adr d ∗
       (d.ctx ↦ₛ enc64 (seedSt512 d.pk)) ∗
       ((s.sp + 48#64) ↦₆₄ z48) ∗
       ((s.sp + 64#64) ↦₆₄ z64) ∗
       ((s.sp + 72#64) ↦₆₄ z72) ∗
       ((s.sp + 80#64) ↦₆₄ z80) ∗
       ((s.sp + 96#64) ↦₆₄ z96) ∗
       ((s.sp + 104#64) ↦₆₄ z104) ∗
       ((s.sp + 112#64) ↦₆₄ z112) ∗
       ((s.sp + 136#64) ↦₆₄ z136) ∗
       ((s.sp + 144#64) ↦₆₄ z144) ∗
       ((s.sp + 152#64) ↦₆₄ z152) ∗ F) post := by
  have hcode := fpk24_hasCode
  simp only [Adr,seed_iv d,C512.st8,pointsTo32_eq_pointsToBytes (d.ap + 8#64),
    unpack32,pointsToBytes_cons,pointsToBytes_nil,sepConj_emp,sepConj_assoc,
    BitVec.add_assoc,BitVec.reduceAdd] at next ⊢
  wp_sym_steps 38
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ _ _ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm,x28]
  · simp [wp_norm]
  · clear next hcode hpc hrun hal x28
    unfold firstWord rev64
    bv_slice
  · clear next hcode hpc hrun hal x28
    simp only [Vec.rvbe]
    unfold prefixWord be32 rev64
    bv_slice

end Harness.Sha2.Fpk24
