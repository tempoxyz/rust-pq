import Harness.Sha2.Xpk24Code
import Harness.Sha2.Xpk24Math
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Sha2.Xpk24Regs
import Harness.Shake.Xpk24Pro
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk24
open Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.ThashVals16
arm64_proof_prelude

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem seed_fields (s : State) (sigp : BitVec 64) (len : Nat)
    (tree : BitVec 64) (kp : BitVec 32) (hL : len < 2^32)
    (z24 z96 z112 z120 z128 z136 z144 z152 z160 z168 z184 z192 z200 z208 z216 z224 z232 z240 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2203e8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = tree)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 (kp))
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (x26 : s.readReg64 (.gpr 26#5) = sigp)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 304#64))
    (next : ∀ (t : State) (c24 c96 c112 c120 c128 c136 c144 c152 c160 c168 c184 c192 c200 c208 c216 c224 c232 c240 : BitVec 64),
      t.pc = 0x220478#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Regs t sigp len tree kp 0 →
      c24 = BitVec.ofNat 64 len →
      c96 = sigp →
      c112 = BitVec.setWidth 64 (((be32 kp).extractLsb' 8 16)) →
      c120 = 0#64 →
      c128 = BitVec.setWidth 64 (((be32 kp).extractLsb' 16 16)) →
      c136 = 0#64 →
      c144 = BitVec.setWidth 64 (((be32 kp).extractLsb' 24 16)) →
      c152 = 0#64 →
      c160 = (((be32 kp).extractLsb' 24 16) ++ ((be32 kp).extractLsb' 16 16) ++ ((be32 kp).extractLsb' 8 16) ++ ((be32 kp).extractLsb' 0 16)) →
      c168 = 0#64 →
      c184 = (rev64 tree >>> 8) →
      c192 = (rev64 tree >>> 16) →
      c200 = (rev64 tree >>> 24) →
      c208 = (rev64 tree >>> 32) →
      c216 = (rev64 tree >>> 40) →
      c224 = (rev64 tree >>> 48) →
      c232 = (rev64 tree >>> 56) →
      c240 = rev64 tree →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ c24) ∗
       ((s.sp + 96#64) ↦₆₄ c96) ∗
       ((s.sp + 112#64) ↦₆₄ c112) ∗
       ((s.sp + 120#64) ↦₆₄ c120) ∗
       ((s.sp + 128#64) ↦₆₄ c128) ∗
       ((s.sp + 136#64) ↦₆₄ c136) ∗
       ((s.sp + 144#64) ↦₆₄ c144) ∗
       ((s.sp + 152#64) ↦₆₄ c152) ∗
       ((s.sp + 160#64) ↦₆₄ c160) ∗
       ((s.sp + 168#64) ↦₆₄ c168) ∗
       ((s.sp + 184#64) ↦₆₄ c184) ∗
       ((s.sp + 192#64) ↦₆₄ c192) ∗
       ((s.sp + 200#64) ↦₆₄ c200) ∗
       ((s.sp + 208#64) ↦₆₄ c208) ∗
       ((s.sp + 216#64) ↦₆₄ c216) ∗
       ((s.sp + 224#64) ↦₆₄ c224) ∗
       ((s.sp + 232#64) ↦₆₄ c232) ∗
       ((s.sp + 240#64) ↦₆₄ c240) ∗
       Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ z24) ∗
       ((s.sp + 96#64) ↦₆₄ z96) ∗
       ((s.sp + 112#64) ↦₆₄ z112) ∗
       ((s.sp + 120#64) ↦₆₄ z120) ∗
       ((s.sp + 128#64) ↦₆₄ z128) ∗
       ((s.sp + 136#64) ↦₆₄ z136) ∗
       ((s.sp + 144#64) ↦₆₄ z144) ∗
       ((s.sp + 152#64) ↦₆₄ z152) ∗
       ((s.sp + 160#64) ↦₆₄ z160) ∗
       ((s.sp + 168#64) ↦₆₄ z168) ∗
       ((s.sp + 184#64) ↦₆₄ z184) ∗
       ((s.sp + 192#64) ↦₆₄ z192) ∗
       ((s.sp + 200#64) ↦₆₄ z200) ∗
       ((s.sp + 208#64) ↦₆₄ z208) ∗
       ((s.sp + 216#64) ↦₆₄ z216) ∗
       ((s.sp + 224#64) ↦₆₄ z224) ∗
       ((s.sp + 232#64) ↦₆₄ z232) ∗
       ((s.sp + 240#64) ↦₆₄ z240) ∗
       Tables ∗ F) post := by
  have hcode := xpk24_hasCode
  simp only [Tables] at next ⊢
  wp_sym_steps 36
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> first | assumption | rfl | exact Harness.Shake.Xpk24.udiv24 len hL
  all_goals try rfl
  all_goals
    try simp only [wp_norm]
    try simp only [
      List.foldl_cons,List.foldl_nil,
      List.range_succ,List.range_zero,
      List.nil_append,List.cons_append]
    try simp (config := {decide := true}) only [evalSimdDupScalar,getSimdLane,BitVec.toNat_ofNat,Nat.reduceMul,ite_true,ite_false]
    simp only [Vec.rvbe, Nat.reduceMod,Nat.reducePow,Nat.reduceShiftRight,Nat.reduceMul,
      show 1#128 <<< (16 : Nat) - 1#128 = 65535#128 from rfl]
    clear hpc hrun hal hcode next x22 x23 x21 x26 x19
    bv_slice

end Harness.Sha2.Xpk24
