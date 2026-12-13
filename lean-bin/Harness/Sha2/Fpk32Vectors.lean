import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Regs
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

private theorem shr8 (v : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 8) = v >>> 8 := by bv_slice

private theorem shr16 (v : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 16) = v >>> 16 := by bv_slice

private theorem shr24 (v : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 24) = v >>> 24 := by bv_slice

set_option maxRecDepth 24000 in
set_option maxHeartbeats 48000000 in
theorem vectors (s : State) (d : Args) (z96 z104 z112 z120 z128 z144 z168 z176 z184 z208 z232 : BitVec 64) (z216 z224 : BitVec 32)
    (g : Good d 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x225710#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x2257ac#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 32#64) ↦₆₄ d.ap) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 112#64) ↦₆₄ (rev64 d.tree >>> 56)) ∗
       ((s.sp + 120#64) ↦₆₄ (rev64 d.tree >>> 48)) ∗
       ((s.sp + 128#64) ↦₆₄ (rev64 d.tree >>> 40)) ∗
       ((s.sp + 144#64) ↦₆₄ (rev64 d.tree >>> 32)) ∗
       ((s.sp + 168#64) ↦₆₄ (rev64 d.tree >>> 24)) ∗
       ((s.sp + 176#64) ↦₆₄ (rev64 d.tree >>> 16)) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 d.tree >>> 8)) ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 (64*d.k)) ∗
       ((s.sp + 216#64) ↦₃₂ d.typ) ∗
       ((s.sp + 224#64) ↦₃₂ d.layer) ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 (32*(d.a+1))) ∗
       Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄ d.ap) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 96#64) ↦₆₄ z96) ∗
       ((s.sp + 104#64) ↦₆₄ z104) ∗
       ((s.sp + 112#64) ↦₆₄ z112) ∗
       ((s.sp + 120#64) ↦₆₄ z120) ∗
       ((s.sp + 128#64) ↦₆₄ z128) ∗
       ((s.sp + 144#64) ↦₆₄ z144) ∗
       ((s.sp + 168#64) ↦₆₄ z168) ∗
       ((s.sp + 176#64) ↦₆₄ z176) ∗
       ((s.sp + 184#64) ↦₆₄ z184) ∗
       ((s.sp + 208#64) ↦₆₄ z208) ∗
       ((s.sp + 216#64) ↦₃₂ z216) ∗
       ((s.sp + 224#64) ↦₃₂ z224) ∗
       ((s.sp + 232#64) ↦₆₄ z232) ∗
       Tables ∗ F) post := by
  have hcode := fpk32_hasCode
  have hk := g.km
  have ha := g.am
  have hs : BitVec.ofNat 64 (d.a+1) <<< 5 = BitVec.ofNat 64 (32*(d.a+1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq];omega
  have hl : BitVec.ofNat 64 d.k <<< 6 = BitVec.ofNat 64 (64*d.k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq];omega
  have safe : (35#32).ult (BitVec.ofNat 32 d.k) = false := by
    simp only [BitVec.ult,BitVec.toNat_ofNat,decide_eq_false_iff_not];omega
  simp only [Tables,sepConj_assoc] at next ⊢
  wp_sym_steps 15
  try simp only [wp_norm,safe,Shake.Fpk16.tr64,Shake.Fpk24.w32_of d.k (by omega),ite_false,Bool.false_eq_true]
  wp_sym_steps 24
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,hl]
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm,Vec.rvbe,shr8,shr16,shr24,Args.start,Nat.zero_mul,Nat.mul_zero] <;> first | assumption | rfl
  · simp [wp_norm]

end Harness.Sha2.Fpk32
