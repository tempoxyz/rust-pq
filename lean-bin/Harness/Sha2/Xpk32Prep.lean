import Harness.Sha2.Xpk32Code
import Harness.Sha2.Xpk32Math
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Vec2
import Harness.Perm
import Harness.Sha2.Xpk32Regs
import Harness.Shake.Xpk32Pro
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Xpk32
open Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.ThashVals16
arm64_proof_prelude

private theorem shr (len : Nat) (h : len < 2^32) :
    BitVec.ofNat 64 len >>> 5 = BitVec.ofNat 64 (len / 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem seed_fields (s : State) (sigp : BitVec 64) (len : Nat)
    (tree : BitVec 64) (kp : BitVec 32) (hL : len < 2^32)
    (z104 z112 z120 z144 z152 z160 z168 z176 z184 z192 z200 z208 z216 z224 z232 z240 z248 z256 z264 : BitVec 64) (z136 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227434#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x24 : s.readReg64 (.gpr 24#5) = tree)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (kp))
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len)
    (x26 : s.readReg64 (.gpr 26#5) = sigp)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 336#64))
    (next : ∀ (t : State) (c104 c112 c120 c144 c152 c160 c168 c176 c184 c192 c200 c208 c216 c224 c232 c240 c248 c256 c264 : BitVec 64) (c136 : BitVec 32),
      t.pc = 0x2274bc#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      Regs t sigp len tree kp 0 →
      c104 = BitVec.ofNat 64 len →
      c112 = sigp →
      c120 = tree →
      c136 = kp →
      c144 = BitVec.setWidth 64 (((be32 kp).extractLsb' 8 16)) →
      c152 = 0#64 →
      c160 = BitVec.setWidth 64 (((be32 kp).extractLsb' 16 16)) →
      c168 = 0#64 →
      c176 = BitVec.setWidth 64 (((be32 kp).extractLsb' 24 16)) →
      c184 = 0#64 →
      c192 = (((be32 kp).extractLsb' 24 16) ++ ((be32 kp).extractLsb' 16 16) ++ ((be32 kp).extractLsb' 8 16) ++ ((be32 kp).extractLsb' 0 16)) →
      c200 = 0#64 →
      c208 = (rev64 tree >>> 8) →
      c216 = (rev64 tree >>> 16) →
      c224 = (rev64 tree >>> 24) →
      c232 = (rev64 tree >>> 32) →
      c240 = (rev64 tree >>> 40) →
      c248 = (rev64 tree >>> 48) →
      c256 = (rev64 tree >>> 56) →
      c264 = rev64 tree →
      SepWP Harness.Text.textProg target t
      (((s.sp + 104#64) ↦₆₄ c104) ∗
       ((s.sp + 112#64) ↦₆₄ c112) ∗
       ((s.sp + 120#64) ↦₆₄ c120) ∗
       ((s.sp + 136#64) ↦₃₂ c136) ∗
       ((s.sp + 144#64) ↦₆₄ c144) ∗
       ((s.sp + 152#64) ↦₆₄ c152) ∗
       ((s.sp + 160#64) ↦₆₄ c160) ∗
       ((s.sp + 168#64) ↦₆₄ c168) ∗
       ((s.sp + 176#64) ↦₆₄ c176) ∗
       ((s.sp + 184#64) ↦₆₄ c184) ∗
       ((s.sp + 192#64) ↦₆₄ c192) ∗
       ((s.sp + 200#64) ↦₆₄ c200) ∗
       ((s.sp + 208#64) ↦₆₄ c208) ∗
       ((s.sp + 216#64) ↦₆₄ c216) ∗
       ((s.sp + 224#64) ↦₆₄ c224) ∗
       ((s.sp + 232#64) ↦₆₄ c232) ∗
       ((s.sp + 240#64) ↦₆₄ c240) ∗
       ((s.sp + 248#64) ↦₆₄ c248) ∗
       ((s.sp + 256#64) ↦₆₄ c256) ∗
       ((s.sp + 264#64) ↦₆₄ c264) ∗
       Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 104#64) ↦₆₄ z104) ∗
       ((s.sp + 112#64) ↦₆₄ z112) ∗
       ((s.sp + 120#64) ↦₆₄ z120) ∗
       ((s.sp + 136#64) ↦₃₂ z136) ∗
       ((s.sp + 144#64) ↦₆₄ z144) ∗
       ((s.sp + 152#64) ↦₆₄ z152) ∗
       ((s.sp + 160#64) ↦₆₄ z160) ∗
       ((s.sp + 168#64) ↦₆₄ z168) ∗
       ((s.sp + 176#64) ↦₆₄ z176) ∗
       ((s.sp + 184#64) ↦₆₄ z184) ∗
       ((s.sp + 192#64) ↦₆₄ z192) ∗
       ((s.sp + 200#64) ↦₆₄ z200) ∗
       ((s.sp + 208#64) ↦₆₄ z208) ∗
       ((s.sp + 216#64) ↦₆₄ z216) ∗
       ((s.sp + 224#64) ↦₆₄ z224) ∗
       ((s.sp + 232#64) ↦₆₄ z232) ∗
       ((s.sp + 240#64) ↦₆₄ z240) ∗
       ((s.sp + 248#64) ↦₆₄ z248) ∗
       ((s.sp + 256#64) ↦₆₄ z256) ∗
       ((s.sp + 264#64) ↦₆₄ z264) ∗
       Tables ∗ F) post := by
  have hcode := xpk32_hasCode
  simp only [Tables] at next ⊢
  wp_sym_steps 34
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm] <;> first | assumption | rfl | exact shr len hL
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
    clear hpc hrun hal hcode next x24 x21 x22 x26 x19
    bv_slice

end Harness.Sha2.Xpk32
