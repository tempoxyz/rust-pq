import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Kg16Specs
import Harness.Sha2.SkBlocks16Blk
import Harness.Sha2.ThashVals16Vec2
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16 Harness.Sha2.SkBlocks16
arm64_proof_prelude

set_option maxRecDepth 36000 in
set_option maxHeartbeats 36000000 in
theorem oneBlock (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (layer kp : BitVec 32) (tree : BitVec 64) (sk : List (BitVec 8)) (hsk : sk.length = 16)
    (i : Nat) (hi : i < 35) (q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 64)
    (lo6 : BitVec.setWidth 8 q6 = kp.extractLsb' 24 8)
    (lo0 : BitVec.setWidth 8 q0 = kp.extractLsb' 16 8)
    (lo2 : BitVec.setWidth 8 q2 = kp.extractLsb' 8 8)
    (lo4 : BitVec.setWidth 8 q4 = kp.extractLsb' 0 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214a8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (64*i))
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 i)
    (x22 : s.readReg64 (.gpr 22#5) = 128#64)
    (x21 : s.readReg64 (.gpr 21#5) = 3#64)
    (x25 : s.readReg64 (.gpr 25#5) = 5#64)
    (x19 : s.readReg64 (.gpr 19#5) = 48#64)
    (x24 : s.readReg64 (.gpr 24#5) = (s.sp + 4848#64))
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 layer)
    (x28 : s.readReg64 (.gpr 28#5) = rev64 tree)
    (next : ∀ t : State, t.pc = (if i+1=35 then 0x214b50#64 else 0x214a8c#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (64*(i+1)) →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ((i+1)) → KeepRegsV [22#5, 21#5, 24#5, 25#5, 26#5, 27#5, 28#5, 19#5] s t →
      SepWP Harness.Text.textProg target t
      ((((s.sp + 4848#64) + BitVec.ofNat 64 (64*i)) ↦ₛ skBlk layer tree kp sk i) ∗
       ((s.sp + 224#64) ↦₆₄ q0) ∗
       ((s.sp + 232#64) ↦₆₄ q1) ∗
       ((s.sp + 240#64) ↦₆₄ q2) ∗
       ((s.sp + 248#64) ↦₆₄ q3) ∗
       ((s.sp + 256#64) ↦₆₄ q4) ∗
       ((s.sp + 264#64) ↦₆₄ q5) ∗
       ((s.sp + 272#64) ↦₆₄ q6) ∗
       ((s.sp + 280#64) ↦₆₄ q7) ∗
       ((s.sp + 296#64) ↦ₛ sk) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((((s.sp + 4848#64) + BitVec.ofNat 64 (64*i)) ↦ₛ List.replicate 64 0#8) ∗
       ((s.sp + 224#64) ↦₆₄ q0) ∗
       ((s.sp + 232#64) ↦₆₄ q1) ∗
       ((s.sp + 240#64) ↦₆₄ q2) ∗
       ((s.sp + 248#64) ↦₆₄ q3) ∗
       ((s.sp + 256#64) ↦₆₄ q4) ∗
       ((s.sp + 264#64) ↦₆₄ q5) ∗
       ((s.sp + 272#64) ↦₆₄ q6) ∗
       ((s.sp + 280#64) ↦₆₄ q7) ∗
       ((s.sp + 296#64) ↦ₛ sk) ∗ F) post := by
  have hcode := sign16_hasCode
  rw [rep64_split,blk_split _ _ _ _ rfl (by simp) (by simp),pts22]
  refine SepWP.weaken_pre
    (Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion (((s.sp + 4848#64) + BitVec.ofNat 64 (64*i)) + 22#64)
      (List.replicate 16 0#8)) (Mgf.ent1 (by sep_focus)
        (pointsToBytes_entails_memRegion (((s.sp + 4848#64) + BitVec.ofNat 64 (64*i)) + 39#64) (List.replicate 23 0#8)) (Entails.refl _))) ?_
  simp only [List.length_replicate,sepConj_assoc]
  wp_sym_steps 38
  refine Mgf.pf (Mgf.f2 (by sep_focus)) (SF.call_memcpy_n hmc _ (((s.sp + 4848#64) + BitVec.ofNat 64 (64*i)) + 22#64) (s.sp + 296#64) sk 16 hsk (by decide)
    _ 0x214b24#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  intro u up ur ua us cu _
  obtain ⟨u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, uV⟩ := cu
  simp only [wp_norm] at us u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 uV
  wp_sym_steps 5
  refine Mgf.pf (by sep_focus) (call_memset hms _ (((s.sp + 4848#64) + BitVec.ofNat 64 (64*i)) + 39#64) 0#8 23 (by decide)
    _ 0x214b38#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *;simpa [wp_norm] using ua
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  intro v vp vr va vs cv _
  obtain ⟨v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, vV⟩ := cv
  simp only [wp_norm] at vs v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 vV
  wp_sym_steps 6
  have h4 : BitVec.ofNat 64 (64*i)+64#64 = BitVec.ofNat 64 (64*(i+1)) := by
    apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h1 : BitVec.ofNat 64 i+1#64 = BitVec.ofNat 64 (i+1) := (BitVec.ofNat_add ..).symm
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [skBlk,shortBlk,adc_bytes]
    rw [blk_split _ _ _ _ (by simp) hsk (by simp),pts22]
    simp only [sepConj_assoc,trunc_layer,ext_app0,lo0,lo2,lo4,lo6,zext_i,
      hi_i i 24 hi (by omega),hi_i i 16 hi (by omega),hi_i i 8 hi (by omega),five_b,zero_b,
      ThashVals16.Vec.rb0,ThashVals16.Vec.rb1,ThashVals16.Vec.rb2,ThashVals16.Vec.rb3,ThashVals16.Vec.rb4,ThashVals16.Vec.rb5,ThashVals16.Vec.rb6,ThashVals16.Vec.rb7]
    frame_perm
  · simp only [wp_norm]
    rw [h4]
    by_cases last : i+1 = 35
    · rw [last];simp <;> omega
    · have ne : BitVec.ofNat 64 (64*(i+1)) ≠ 2240#64 := by
        intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
      simp [last,ne] <;> omega
  · simp [wp_norm,vr]
  · unfold State.spAligned at *;simpa [wp_norm] using va
  · simp [wp_norm,vs,us]
  · simp [wp_norm,h4]
  · simp [wp_norm,h1]
  · refine ⟨fun r h => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm,v22, v21, v24, v25, v26, v27, v28, v19, u22, u21, u24, u25, u26, u27, u28, u19]
    · simp [wp_norm] at uV vV ⊢;rw [vV,uV]

end Harness.Sha2.Sign16
