import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Regs
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.ThashVals16
arm64_proof_prelude

private theorem shr8 (v : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 8) = v >>> 8 := by bv_slice

private theorem shr16 (v : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 16) = v >>> 16 := by bv_slice

private theorem shr24 (v : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 24) = v >>> 24 := by bv_slice

set_option maxRecDepth 24000 in
set_option maxHeartbeats 48000000 in
theorem vectors (s : State) (d : Args) (z320 z328 z360 z368 z384 z400 z416 z424 z432 z448 z496 : BitVec 64) (z336 z344 z352 z464 z480 : BitVec 32)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217440#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.a+1))
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x2174e8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 320#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 328#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 336#64) ↦₃₂ (be32 d.kp >>> 24)) ∗
       ((s.sp + 344#64) ↦₃₂ (be32 d.kp >>> 16)) ∗
       ((s.sp + 352#64) ↦₃₂ (be32 d.kp >>> 8)) ∗
       ((s.sp + 360#64) ↦₆₄ (rev64 d.tree >>> 56)) ∗
       ((s.sp + 368#64) ↦₆₄ (rev64 d.tree >>> 48)) ∗
       ((s.sp + 384#64) ↦₆₄ (rev64 d.tree >>> 40)) ∗
       ((s.sp + 400#64) ↦₆₄ (rev64 d.tree >>> 32)) ∗
       ((s.sp + 416#64) ↦₆₄ (rev64 d.tree >>> 24)) ∗
       ((s.sp + 424#64) ↦₆₄ (rev64 d.tree >>> 16)) ∗
       ((s.sp + 432#64) ↦₆₄ (rev64 d.tree >>> 8)) ∗
       ((s.sp + 448#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 464#64) ↦₃₂ d.typ) ∗
       ((s.sp + 480#64) ↦₃₂ d.layer) ∗
       ((s.sp + 496#64) ↦₆₄ BitVec.ofNat 64 (16*(d.a+1))) ∗
       Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 320#64) ↦₆₄ z320) ∗
       ((s.sp + 328#64) ↦₆₄ z328) ∗
       ((s.sp + 336#64) ↦₃₂ z336) ∗
       ((s.sp + 344#64) ↦₃₂ z344) ∗
       ((s.sp + 352#64) ↦₃₂ z352) ∗
       ((s.sp + 360#64) ↦₆₄ z360) ∗
       ((s.sp + 368#64) ↦₆₄ z368) ∗
       ((s.sp + 384#64) ↦₆₄ z384) ∗
       ((s.sp + 400#64) ↦₆₄ z400) ∗
       ((s.sp + 416#64) ↦₆₄ z416) ∗
       ((s.sp + 424#64) ↦₆₄ z424) ∗
       ((s.sp + 432#64) ↦₆₄ z432) ∗
       ((s.sp + 448#64) ↦₆₄ z448) ∗
       ((s.sp + 464#64) ↦₃₂ z464) ∗
       ((s.sp + 480#64) ↦₃₂ z480) ∗
       ((s.sp + 496#64) ↦₆₄ z496) ∗
       Tables ∗ F) post := by
  have hcode := fpk16_hasCode
  have hk := g.km
  have ha := g.am
  have hs : BitVec.ofNat 64 (d.a+1) <<< 4 = BitVec.ofNat 64 (16*(d.a+1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq];omega
  have hl : BitVec.ofNat 64 d.k <<< 6 = BitVec.ofNat 64 (64*d.k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq];omega
  have safe : (35#32).ult (BitVec.ofNat 32 d.k) = false := by
    simp only [BitVec.ult,BitVec.toNat_ofNat,decide_eq_false_iff_not];omega
  simp only [Tables,sepConj_assoc] at next ⊢
  wp_sym_steps 34
  try simp only [wp_norm,safe,Shake.Fpk24.w32_of d.k (by omega),ite_false,Bool.false_eq_true]
  wp_sym_steps 8
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm,Vec.rvbe,hs,shr8,shr16,shr24]
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm,Vec.rvbe,Args.start,Nat.zero_mul,Nat.mul_zero] <;> first | assumption | rfl
  · simp [wp_norm]

end Harness.Sha2.Fpk16
