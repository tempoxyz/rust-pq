import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Secret
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Sha2.SignRev
import Harness.Sha2.ThashVals16NeonA
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24
arm64_proof_prelude

set_option maxRecDepth 40000 in
set_option maxHeartbeats 58000000 in
theorem cache (s : State) (d : Info) (dp : BitVec 64) (a k : Nat) (aux : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21cc70#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k)
    (x29 : s.readReg64 (.gpr 29#5) = aux)
    (next : ∀ (t : State) (y60 : BitVec 32) (y64 : BitVec 64) (y72 : BitVec 64) (y84 : BitVec 32) (y88 : BitVec 32) (y92 : BitVec 32) (y96 : BitVec 64) (y104 : BitVec 64) (y120 : BitVec 32) (y136 : BitVec 32) (y144 : BitVec 32) (y160 : BitVec 32) (y176 : BitVec 32) (y192 : BitVec 64) (y208 : BitVec 64) (y224 : BitVec 64) (y256 : BitVec 32) (y268 : BitVec 32) (y272 : BitVec 32) (y288 : BitVec 32) (y304 : BitVec 32) (y320 : BitVec 32) (y368 : BitVec 64) (y376 : BitVec 64) (y664 : BitVec 64) (y672 : BitVec 64) (y680 : BitVec 64),
      t.pc = 0x21cdd0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 18#5) = (s.sp + 4976#64) →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 0 →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 0 →
      t.readReg64 (.gpr 20#5) = 1#64 →
      (∀ r ∈ [21#5, 28#5], t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧ (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      True →
      y60 = ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ 128#8 ++ 0#8) →
      y64 = (0x0#32 ++ 0x0#32) →
      y72 = (0x370#32 ++ 0x0#32) →
      y84 = (iv d).2.2.2.2.2.2.2 →
      y88 = (iv d).2.2.2.2.2.2.1 →
      y92 = ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8)) →
      y96 = (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8))) →
      y104 = (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))) →
      y120 = ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8) →
      y136 = ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8) →
      y144 = (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8) →
      y160 = ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8) →
      y176 = (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8))) →
      y192 = aux →
      y208 = BitVec.ofNat 64 k →
      y224 = dp →
      y256 = (iv d).2.2.2.2.2.1 →
      y268 = (iv d).2.2.2.2.1 →
      y272 = (iv d).2.2.2.1 →
      y288 = (iv d).2.2.1 →
      y304 = (iv d).2.1 →
      y320 = (iv d).1 →
      y664 = 0#64 →
      y672 = 1#64 →
      y680 = 0#64 →
      SepWP Harness.Text.textProg target t
      (((s.sp + 60#64) ↦₃₂ y60) ∗
       ((s.sp + 64#64) ↦₆₄ y64) ∗
       ((s.sp + 72#64) ↦₆₄ y72) ∗
       ((s.sp + 84#64) ↦₃₂ y84) ∗
       ((s.sp + 88#64) ↦₃₂ y88) ∗
       ((s.sp + 92#64) ↦₃₂ y92) ∗
       ((s.sp + 96#64) ↦₆₄ y96) ∗
       ((s.sp + 104#64) ↦₆₄ y104) ∗
       ((s.sp + 120#64) ↦₃₂ y120) ∗
       ((s.sp + 136#64) ↦₃₂ y136) ∗
       ((s.sp + 144#64) ↦₃₂ y144) ∗
       ((s.sp + 160#64) ↦₃₂ y160) ∗
       ((s.sp + 176#64) ↦₃₂ y176) ∗
       ((s.sp + 192#64) ↦₆₄ y192) ∗
       ((s.sp + 208#64) ↦₆₄ y208) ∗
       ((s.sp + 224#64) ↦₆₄ y224) ∗
       ((s.sp + 256#64) ↦₃₂ y256) ∗
       ((s.sp + 268#64) ↦₃₂ y268) ∗
       ((s.sp + 272#64) ↦₃₂ y272) ∗
       ((s.sp + 288#64) ↦₃₂ y288) ∗
       ((s.sp + 304#64) ↦₃₂ y304) ∗
       ((s.sp + 320#64) ↦₃₂ y320) ∗
       ((s.sp + 368#64) ↦₆₄ y368) ∗
       ((s.sp + 376#64) ↦₆₄ y376) ∗
       ((s.sp + 664#64) ↦₆₄ y664) ∗
       ((s.sp + 672#64) ↦₆₄ y672) ∗
       ((s.sp + 680#64) ↦₆₄ y680) ∗
       ((s.sp + 392#64) ↦₁₆ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8))) ∗
       ((s.sp + 394#64) ↦₁₆ ((d.sk.getD 3 0#8) ++ (d.sk.getD 2 0#8))) ∗
       ((s.sp + 396#64) ↦₁₆ ((d.sk.getD 5 0#8) ++ (d.sk.getD 4 0#8))) ∗
       ((s.sp + 398#64) ↦₁₆ ((d.sk.getD 7 0#8) ++ (d.sk.getD 6 0#8))) ∗
       ((s.sp + 400#64) ↦₁₆ ((d.sk.getD 9 0#8) ++ (d.sk.getD 8 0#8))) ∗
       ((s.sp + 402#64) ↦₁₆ ((d.sk.getD 11 0#8) ++ (d.sk.getD 10 0#8))) ∗
       ((s.sp + 404#64) ↦₁₆ ((d.sk.getD 13 0#8) ++ (d.sk.getD 12 0#8))) ∗
       ((s.sp + 406#64) ↦₁₆ ((d.sk.getD 15 0#8) ++ (d.sk.getD 14 0#8))) ∗
       ((s.sp + 408#64) ↦₁₆ ((d.sk.getD 17 0#8) ++ (d.sk.getD 16 0#8))) ∗
       ((s.sp + 410#64) ↦₁₆ ((d.sk.getD 19 0#8) ++ (d.sk.getD 18 0#8))) ∗
       ((s.sp + 412#64) ↦₁₆ ((d.sk.getD 21 0#8) ++ (d.sk.getD 20 0#8))) ∗
       ((s.sp + 414#64) ↦₁₆ ((d.sk.getD 23 0#8) ++ (d.sk.getD 22 0#8))) ∗
       ((s.sp + 560#64) ↦₃₂ (iv d).1) ∗
       ((s.sp + 564#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 568#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 572#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 576#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 580#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 584#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 588#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 688#64) ↦₆₄ d.tree) ∗
       ((s.sp + 696#64) ↦₈ 0#8) ∗
       ((s.sp + 704#64) ↦₃₂ d.kp) ∗
       ((s.sp + 4984#64) ↦₆₄ dp) ∗
       (0x200210#64 ↦₆₄ᵣ 0#64) ∗ (0x200218#64 ↦₆₄ᵣ 0x37000000000#64) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 60#64) 4 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 84#64) 4 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 120#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 144#64) 4 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 176#64) 4 ∗
       memRegion (s.sp + 192#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 256#64) 4 ∗
       memRegion (s.sp + 268#64) 4 ∗
       memRegion (s.sp + 272#64) 4 ∗
       memRegion (s.sp + 288#64) 4 ∗
       memRegion (s.sp + 304#64) 4 ∗
       memRegion (s.sp + 320#64) 4 ∗
       memRegion (s.sp + 368#64) 8 ∗
       memRegion (s.sp + 376#64) 8 ∗
       memRegion (s.sp + 664#64) 8 ∗
       memRegion (s.sp + 672#64) 8 ∗
       memRegion (s.sp + 680#64) 8 ∗
       ((s.sp + 392#64) ↦₁₆ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8))) ∗
       ((s.sp + 394#64) ↦₁₆ ((d.sk.getD 3 0#8) ++ (d.sk.getD 2 0#8))) ∗
       ((s.sp + 396#64) ↦₁₆ ((d.sk.getD 5 0#8) ++ (d.sk.getD 4 0#8))) ∗
       ((s.sp + 398#64) ↦₁₆ ((d.sk.getD 7 0#8) ++ (d.sk.getD 6 0#8))) ∗
       ((s.sp + 400#64) ↦₁₆ ((d.sk.getD 9 0#8) ++ (d.sk.getD 8 0#8))) ∗
       ((s.sp + 402#64) ↦₁₆ ((d.sk.getD 11 0#8) ++ (d.sk.getD 10 0#8))) ∗
       ((s.sp + 404#64) ↦₁₆ ((d.sk.getD 13 0#8) ++ (d.sk.getD 12 0#8))) ∗
       ((s.sp + 406#64) ↦₁₆ ((d.sk.getD 15 0#8) ++ (d.sk.getD 14 0#8))) ∗
       ((s.sp + 408#64) ↦₁₆ ((d.sk.getD 17 0#8) ++ (d.sk.getD 16 0#8))) ∗
       ((s.sp + 410#64) ↦₁₆ ((d.sk.getD 19 0#8) ++ (d.sk.getD 18 0#8))) ∗
       ((s.sp + 412#64) ↦₁₆ ((d.sk.getD 21 0#8) ++ (d.sk.getD 20 0#8))) ∗
       ((s.sp + 414#64) ↦₁₆ ((d.sk.getD 23 0#8) ++ (d.sk.getD 22 0#8))) ∗
       ((s.sp + 560#64) ↦₃₂ (iv d).1) ∗
       ((s.sp + 564#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 568#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 572#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 576#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 580#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 584#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 588#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 688#64) ↦₆₄ d.tree) ∗
       ((s.sp + 696#64) ↦₈ 0#8) ∗
       ((s.sp + 704#64) ↦₃₂ d.kp) ∗
       ((s.sp + 4984#64) ↦₆₄ dp) ∗
       (0x200210#64 ↦₆₄ᵣ 0#64) ∗ (0x200218#64 ↦₆₄ᵣ 0x37000000000#64) ∗ F) post := by
  have hcode := sign24_hasCode
  have c : (s.sp + 392#64) ||| 2#64 = s.sp + 394#64 := by
    have h : s.sp.toNat % 16 = 0 := by
      have hv := congrArg BitVec.toNat (show s.sp &&& 15#64 = 0#64 from eq_of_beq hal)
      rw [BitVec.toNat_and,show (15#64).toNat = 2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod] at hv
      exact hv
    have clean : (s.sp + 392#64) &&& 7#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and,show (7#64).toNat = 2^3-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
    rw [show s.sp + 394#64 = (s.sp + 392#64)+2#64 from by rw [BitVec.add_assoc];rfl]
    symm;apply BitVec.add_eq_or_of_and_eq_zero
    rw [show 2#64 = 7#64 &&& 2#64 from rfl,← BitVec.and_assoc,clean];rfl
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z680 => ?_
  refine SepWP.exists_elim fun z672 => ?_
  refine SepWP.exists_elim fun z664 => ?_
  refine SepWP.exists_elim fun z376 => ?_
  refine SepWP.exists_elim fun z368 => ?_
  refine SepWP.exists_elim fun z320 => ?_
  refine SepWP.exists_elim fun z304 => ?_
  refine SepWP.exists_elim fun z288 => ?_
  refine SepWP.exists_elim fun z272 => ?_
  refine SepWP.exists_elim fun z268 => ?_
  refine SepWP.exists_elim fun z256 => ?_
  refine SepWP.exists_elim fun z224 => ?_
  refine SepWP.exists_elim fun z208 => ?_
  refine SepWP.exists_elim fun z192 => ?_
  refine SepWP.exists_elim fun z176 => ?_
  refine SepWP.exists_elim fun z160 => ?_
  refine SepWP.exists_elim fun z144 => ?_
  refine SepWP.exists_elim fun z136 => ?_
  refine SepWP.exists_elim fun z120 => ?_
  refine SepWP.exists_elim fun z104 => ?_
  refine SepWP.exists_elim fun z96 => ?_
  refine SepWP.exists_elim fun z92 => ?_
  refine SepWP.exists_elim fun z88 => ?_
  refine SepWP.exists_elim fun z84 => ?_
  refine SepWP.exists_elim fun z72 => ?_
  refine SepWP.exists_elim fun z64 => ?_
  refine SepWP.exists_elim fun z60 => ?_
  wp_sym_steps 6
  rw [c]
  wp_sym_steps 77
  refine next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  all_goals clear next hcode hpc hrun hal x26 x27 x29 c
  all_goals try simp (config := {decide := true}) only [ThashVals16.rv_w, ThashVals16.rv_r64, ThashVals16.rv_pc, ThashVals16.rv_mem, ite_true, ite_false]
  all_goals repeat rw [Signing.reverseLane]
  all_goals try simp only [rev32_64, rev64]
  all_goals bv_slice

end Harness.Sha2.Sign24
