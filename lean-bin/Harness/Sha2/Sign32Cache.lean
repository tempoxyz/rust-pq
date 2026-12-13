import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Secret
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Sha2.SignRev
import Harness.Sha2.ThashVals16NeonA
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32
arm64_proof_prelude

set_option maxRecDepth 40000 in
set_option maxHeartbeats 58000000 in
theorem cache (s : State) (d : Info) (dp : BitVec 64) (a k : Nat) (aux cur : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223864#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k)
    (x28 : s.readReg64 (.gpr 28#5) = aux)
    (x29 : s.readReg64 (.gpr 29#5) = cur)
    (next : ∀ (t : State) (y56 : BitVec 64) (y64 : BitVec 64) (y76 : BitVec 32) (y80 : BitVec 64) (y88 : BitVec 32) (y92 : BitVec 32) (y96 : BitVec 64) (y104 : BitVec 64) (y124 : BitVec 32) (y128 : BitVec 32) (y132 : BitVec 32) (y136 : BitVec 32) (y140 : BitVec 32) (y144 : BitVec 64) (y152 : BitVec 64) (y160 : BitVec 64) (y184 : BitVec 32) (y188 : BitVec 32) (y192 : BitVec 32) (y196 : BitVec 32) (y200 : BitVec 32) (y216 : BitVec 32) (y240 : BitVec 64) (y248 : BitVec 64) (y528 : BitVec 64) (y536 : BitVec 64) (y544 : BitVec 64) (y4936 : BitVec 32),
      t.pc = 0x2239d4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 17#5) = (s.sp + 616#64) →
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 0 →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 0 →
      t.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (iv d).2.1 →
      t.readReg64 (.gpr 23#5) = 1#64 →
      (∀ r ∈ [20#5, 21#5], t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧ (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      BitVec.truncate 64 (t.readVReg128 8#5) = (((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ (d.sk.getD 24 0#8) ++ (d.sk.getD 25 0#8)) ++ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) →
      y56 = aux →
      y64 = BitVec.ofNat 64 k →
      y76 = ((d.sk.getD 30 0#8) ++ (d.sk.getD 31 0#8) ++ 128#8 ++ 0#8) →
      y80 = (0x3b0#32 ++ 0x0#32) →
      y88 = (iv d).2.1 →
      y92 = ((d.sk.getD 26 0#8) ++ (d.sk.getD 27 0#8) ++ (d.sk.getD 28 0#8) ++ (d.sk.getD 29 0#8)) →
      y96 = (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8))) →
      y104 = (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))) →
      y124 = ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8) →
      y128 = ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8) →
      y132 = (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8) →
      y136 = ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8) →
      y140 = (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8))) →
      y144 = cur →
      y152 = BitVec.ofNat 64 a →
      y160 = dp →
      y184 = (iv d).2.2.2.2.2.2.2 →
      y188 = (iv d).2.2.2.2.2.2.1 →
      y192 = (iv d).2.2.2.2.2.1 →
      y196 = (iv d).2.2.2.2.1 →
      y200 = (iv d).2.2.2.1 →
      y216 = (iv d).2.2.1 →
      y528 = 0#64 →
      y536 = 1#64 →
      y544 = 0#64 →
      y4936 = (iv d).1 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 56#64) ↦₆₄ y56) ∗
       ((s.sp + 64#64) ↦₆₄ y64) ∗
       ((s.sp + 76#64) ↦₃₂ y76) ∗
       ((s.sp + 80#64) ↦₆₄ y80) ∗
       ((s.sp + 88#64) ↦₃₂ y88) ∗
       ((s.sp + 92#64) ↦₃₂ y92) ∗
       ((s.sp + 96#64) ↦₆₄ y96) ∗
       ((s.sp + 104#64) ↦₆₄ y104) ∗
       ((s.sp + 124#64) ↦₃₂ y124) ∗
       ((s.sp + 128#64) ↦₃₂ y128) ∗
       ((s.sp + 132#64) ↦₃₂ y132) ∗
       ((s.sp + 136#64) ↦₃₂ y136) ∗
       ((s.sp + 140#64) ↦₃₂ y140) ∗
       ((s.sp + 144#64) ↦₆₄ y144) ∗
       ((s.sp + 152#64) ↦₆₄ y152) ∗
       ((s.sp + 160#64) ↦₆₄ y160) ∗
       ((s.sp + 184#64) ↦₃₂ y184) ∗
       ((s.sp + 188#64) ↦₃₂ y188) ∗
       ((s.sp + 192#64) ↦₃₂ y192) ∗
       ((s.sp + 196#64) ↦₃₂ y196) ∗
       ((s.sp + 200#64) ↦₃₂ y200) ∗
       ((s.sp + 216#64) ↦₃₂ y216) ∗
       ((s.sp + 240#64) ↦₆₄ y240) ∗
       ((s.sp + 248#64) ↦₆₄ y248) ∗
       ((s.sp + 528#64) ↦₆₄ y528) ∗
       ((s.sp + 536#64) ↦₆₄ y536) ∗
       ((s.sp + 544#64) ↦₆₄ y544) ∗
       ((s.sp + 4936#64) ↦₃₂ y4936) ∗
       ((s.sp + 256#64) ↦₁₆ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8))) ∗
       ((s.sp + 258#64) ↦₁₆ ((d.sk.getD 3 0#8) ++ (d.sk.getD 2 0#8))) ∗
       ((s.sp + 260#64) ↦₁₆ ((d.sk.getD 5 0#8) ++ (d.sk.getD 4 0#8))) ∗
       ((s.sp + 262#64) ↦₁₆ ((d.sk.getD 7 0#8) ++ (d.sk.getD 6 0#8))) ∗
       ((s.sp + 264#64) ↦₁₆ ((d.sk.getD 9 0#8) ++ (d.sk.getD 8 0#8))) ∗
       ((s.sp + 266#64) ↦₁₆ ((d.sk.getD 11 0#8) ++ (d.sk.getD 10 0#8))) ∗
       ((s.sp + 268#64) ↦₁₆ ((d.sk.getD 13 0#8) ++ (d.sk.getD 12 0#8))) ∗
       ((s.sp + 270#64) ↦₁₆ ((d.sk.getD 15 0#8) ++ (d.sk.getD 14 0#8))) ∗
       ((s.sp + 272#64) ↦₁₆ ((d.sk.getD 17 0#8) ++ (d.sk.getD 16 0#8))) ∗
       ((s.sp + 274#64) ↦₁₆ ((d.sk.getD 19 0#8) ++ (d.sk.getD 18 0#8))) ∗
       ((s.sp + 276#64) ↦₁₆ ((d.sk.getD 21 0#8) ++ (d.sk.getD 20 0#8))) ∗
       ((s.sp + 278#64) ↦₁₆ ((d.sk.getD 23 0#8) ++ (d.sk.getD 22 0#8))) ∗
       ((s.sp + 280#64) ↦₁₆ ((d.sk.getD 25 0#8) ++ (d.sk.getD 24 0#8))) ∗
       ((s.sp + 282#64) ↦₁₆ ((d.sk.getD 27 0#8) ++ (d.sk.getD 26 0#8))) ∗
       ((s.sp + 284#64) ↦₁₆ ((d.sk.getD 29 0#8) ++ (d.sk.getD 28 0#8))) ∗
       ((s.sp + 286#64) ↦₁₆ ((d.sk.getD 31 0#8) ++ (d.sk.getD 30 0#8))) ∗
       ((s.sp + 472#64) ↦₃₂ (iv d).1) ∗
       ((s.sp + 476#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 480#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 484#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 488#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 492#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 496#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 500#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 560#64) ↦₆₄ d.tree) ∗
       ((s.sp + 568#64) ↦₈ 0#8) ∗
       ((s.sp + 576#64) ↦₃₂ d.kp) ∗
       ((s.sp + 624#64) ↦₆₄ dp) ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 76#64) 4 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 184#64) 4 ∗
       memRegion (s.sp + 188#64) 4 ∗
       memRegion (s.sp + 192#64) 4 ∗
       memRegion (s.sp + 196#64) 4 ∗
       memRegion (s.sp + 200#64) 4 ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 528#64) 8 ∗
       memRegion (s.sp + 536#64) 8 ∗
       memRegion (s.sp + 544#64) 8 ∗
       memRegion (s.sp + 4936#64) 4 ∗
       ((s.sp + 256#64) ↦₁₆ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8))) ∗
       ((s.sp + 258#64) ↦₁₆ ((d.sk.getD 3 0#8) ++ (d.sk.getD 2 0#8))) ∗
       ((s.sp + 260#64) ↦₁₆ ((d.sk.getD 5 0#8) ++ (d.sk.getD 4 0#8))) ∗
       ((s.sp + 262#64) ↦₁₆ ((d.sk.getD 7 0#8) ++ (d.sk.getD 6 0#8))) ∗
       ((s.sp + 264#64) ↦₁₆ ((d.sk.getD 9 0#8) ++ (d.sk.getD 8 0#8))) ∗
       ((s.sp + 266#64) ↦₁₆ ((d.sk.getD 11 0#8) ++ (d.sk.getD 10 0#8))) ∗
       ((s.sp + 268#64) ↦₁₆ ((d.sk.getD 13 0#8) ++ (d.sk.getD 12 0#8))) ∗
       ((s.sp + 270#64) ↦₁₆ ((d.sk.getD 15 0#8) ++ (d.sk.getD 14 0#8))) ∗
       ((s.sp + 272#64) ↦₁₆ ((d.sk.getD 17 0#8) ++ (d.sk.getD 16 0#8))) ∗
       ((s.sp + 274#64) ↦₁₆ ((d.sk.getD 19 0#8) ++ (d.sk.getD 18 0#8))) ∗
       ((s.sp + 276#64) ↦₁₆ ((d.sk.getD 21 0#8) ++ (d.sk.getD 20 0#8))) ∗
       ((s.sp + 278#64) ↦₁₆ ((d.sk.getD 23 0#8) ++ (d.sk.getD 22 0#8))) ∗
       ((s.sp + 280#64) ↦₁₆ ((d.sk.getD 25 0#8) ++ (d.sk.getD 24 0#8))) ∗
       ((s.sp + 282#64) ↦₁₆ ((d.sk.getD 27 0#8) ++ (d.sk.getD 26 0#8))) ∗
       ((s.sp + 284#64) ↦₁₆ ((d.sk.getD 29 0#8) ++ (d.sk.getD 28 0#8))) ∗
       ((s.sp + 286#64) ↦₁₆ ((d.sk.getD 31 0#8) ++ (d.sk.getD 30 0#8))) ∗
       ((s.sp + 472#64) ↦₃₂ (iv d).1) ∗
       ((s.sp + 476#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 480#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 484#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 488#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 492#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 496#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 500#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 560#64) ↦₆₄ d.tree) ∗
       ((s.sp + 568#64) ↦₈ 0#8) ∗
       ((s.sp + 576#64) ↦₃₂ d.kp) ∗
       ((s.sp + 624#64) ↦₆₄ dp) ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64) ∗ F) post := by
  have hcode := sign32_hasCode
  have c : (s.sp + 256#64) ||| 2#64 = s.sp + 258#64 := by
    have h : s.sp.toNat % 16 = 0 := by
      have hv := congrArg BitVec.toNat (show s.sp &&& 15#64 = 0#64 from eq_of_beq hal)
      rw [BitVec.toNat_and,show (15#64).toNat = 2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod] at hv
      exact hv
    have clean : (s.sp + 256#64) &&& 7#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and,show (7#64).toNat = 2^3-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
    rw [show s.sp + 258#64 = (s.sp + 256#64)+2#64 from by rw [BitVec.add_assoc];rfl]
    symm;apply BitVec.add_eq_or_of_and_eq_zero
    rw [show 2#64 = 7#64 &&& 2#64 from rfl,← BitVec.and_assoc,clean];rfl
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z4936 => ?_
  refine SepWP.exists_elim fun z544 => ?_
  refine SepWP.exists_elim fun z536 => ?_
  refine SepWP.exists_elim fun z528 => ?_
  refine SepWP.exists_elim fun z248 => ?_
  refine SepWP.exists_elim fun z240 => ?_
  refine SepWP.exists_elim fun z216 => ?_
  refine SepWP.exists_elim fun z200 => ?_
  refine SepWP.exists_elim fun z196 => ?_
  refine SepWP.exists_elim fun z192 => ?_
  refine SepWP.exists_elim fun z188 => ?_
  refine SepWP.exists_elim fun z184 => ?_
  refine SepWP.exists_elim fun z160 => ?_
  refine SepWP.exists_elim fun z152 => ?_
  refine SepWP.exists_elim fun z144 => ?_
  refine SepWP.exists_elim fun z140 => ?_
  refine SepWP.exists_elim fun z136 => ?_
  refine SepWP.exists_elim fun z132 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  refine SepWP.exists_elim fun z124 => ?_
  refine SepWP.exists_elim fun z104 => ?_
  refine SepWP.exists_elim fun z96 => ?_
  refine SepWP.exists_elim fun z92 => ?_
  refine SepWP.exists_elim fun z88 => ?_
  refine SepWP.exists_elim fun z80 => ?_
  refine SepWP.exists_elim fun z76 => ?_
  refine SepWP.exists_elim fun z64 => ?_
  refine SepWP.exists_elim fun z56 => ?_
  wp_sym_steps 6
  rw [c]
  wp_sym_steps 81
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · simp [wp_norm] <;> assumption
  · refine ⟨fun r h => ?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
  all_goals try rfl
  all_goals try exact True.intro
  all_goals clear next hcode hpc hrun hal x27 x26 x28 x29 c
  all_goals try simp (config := {decide := true}) only [ThashVals16.rv_w, ThashVals16.rv_r64, ThashVals16.rv_pc, ThashVals16.rv_mem, ite_true, ite_false]
  all_goals repeat rw [Signing.reverseLane]
  all_goals try simp only [rev32_64, rev64]
  all_goals bv_slice

end Harness.Sha2.Sign32
