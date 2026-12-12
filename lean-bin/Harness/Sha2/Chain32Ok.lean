import Harness.Sha2.Chain32Frame
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg32
arm64_proof_prelude

theorem chainOut_zero (st : List (BitVec 32)) (bs : List (BitVec 8)) (sL eL : List (BitVec 32)) :
    chainOut st bs sL eL 0 = [] := by simp [chainOut]

theorem chainOut_zero_app (st : List (BitVec 32)) (bs : List (BitVec 8)) (sL eL : List (BitVec 32)) :
    chainOut st bs sL eL 0 ++ bs.drop (64 * 0) = bs := by simp [chainOut]

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 20000 in
/-- Exact callee-saved registers and stack; either or both counter arrays may be read-only. -/
theorem chain_with (rs re : Bool) (hms : MemsetOk) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x226968#64 (chainWith rs re) := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨stp, st, bp, bs, len, c3, sL, c5, eL⟩ R s0 hpc hrun hpre hal
  simp only [chainWith] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0,hx1,hx2,hx3,hx4,hx5,hx6,hst,hbs,hnS,hnE,hn,hlS,hlE⟩,hm⟩ := hpre
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := list8 st hst
  refine ⟨_,hm,?_⟩
  clear hm
  rw [stackFrameAt_eq_memRegion _ 800 (by decide),view,enc32_cells8]
  simp (config := {maxSteps := 500000}) only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun u792 => ?_
  refine SepWP.exists_elim fun u784 => ?_
  refine SepWP.exists_elim fun u776 => ?_
  refine SepWP.exists_elim fun u768 => ?_
  refine SepWP.exists_elim fun u760 => ?_
  refine SepWP.exists_elim fun u752 => ?_
  refine SepWP.exists_elim fun u744 => ?_
  refine SepWP.exists_elim fun u736 => ?_
  refine SepWP.exists_elim fun u728 => ?_
  refine SepWP.exists_elim fun u720 => ?_
  refine SepWP.exists_elim fun u712 => ?_
  refine SepWP.exists_elim fun u704 => ?_
  refine SepWP.exists_elim fun u700 => ?_
  refine SepWP.exists_elim fun u696 => ?_
  refine SepWP.exists_elim fun u688 => ?_
  refine SepWP.exists_elim fun u168 => ?_
  refine SepWP.exists_elim fun u160 => ?_
  refine SepWP.exists_elim fun u156 => ?_
  refine SepWP.exists_elim fun u152 => ?_
  refine SepWP.exists_elim fun u148 => ?_
  refine SepWP.exists_elim fun u144 => ?_
  refine SepWP.exists_elim fun u140 => ?_
  refine SepWP.exists_elim fun u120 => ?_
  refine SepWP.exists_elim fun u112 => ?_
  refine SepWP.exists_elim fun u108 => ?_
  refine SepWP.exists_elim fun u104 => ?_
  refine SepWP.exists_elim fun u100 => ?_
  refine SepWP.exists_elim fun u96 => ?_
  refine SepWP.exists_elim fun u92 => ?_
  refine SepWP.exists_elim fun u88 => ?_
  refine SepWP.exists_elim fun u84 => ?_
  refine SepWP.exists_elim fun u80 => ?_
  refine SepWP.exists_elim fun u76 => ?_
  refine SepWP.exists_elim fun u72 => ?_
  refine SepWP.exists_elim fun u68 => ?_
  refine SepWP.exists_elim fun u64 => ?_
  refine SepWP.exists_elim fun u56 => ?_
  refine SepWP.exists_elim fun u48 => ?_
  refine SepWP.exists_elim fun u40 => ?_
  refine SepWP.exists_elim fun u32 => ?_
  refine SepWP.exists_elim fun u24 => ?_
  refine SepWP.exists_elim fun u16 => ?_
  let S := s0.sp - 800#64
  refine Sched.pre_eq ?_ (cpro s0 S stp bp c3 c5 w0 w1 w2 w3 w4 w5 w6 w7 len sL.length eL.length hn hnS hnE hlS hlE
    u16 u24 u32 u56 u688 u704 u712 u720 u728 u736 u744 u752 u760 u768 u776 u784 u792 u72 u76 u80 u84 u88 u92 u96 u100
    (memRegion (S + 176#64) 256 ∗
       memRegion (S + 432#64) 256 ∗
       ((S + 68#64) ↦₃₂ u68) ∗
       ((S + 104#64) ↦₃₂ u104) ∗
       ((S + 108#64) ↦₃₂ u108) ∗
       ((S + 140#64) ↦₃₂ u140) ∗
       ((S + 144#64) ↦₃₂ u144) ∗
       ((S + 148#64) ↦₃₂ u148) ∗
       ((S + 152#64) ↦₃₂ u152) ∗
       ((S + 156#64) ↦₃₂ u156) ∗
       ((S + 696#64) ↦₃₂ u696) ∗
       ((S + 700#64) ↦₃₂ u700) ∗
       ((S + 40#64) ↦₆₄ u40) ∗
       ((S + 48#64) ↦₆₄ u48) ∗
       ((S + 112#64) ↦₆₄ u112) ∗
       ((S + 120#64) ↦₆₄ u120) ∗
       ((S + 160#64) ↦₆₄ u160) ∗
       ((S + 168#64) ↦₆₄ u168) ∗
       memRegion S 16 ∗
       ((S + 64#64) ↦₃₂ u64) ∗
       memRegion (S + 128#64) 12 ∗ KTab ∗ bounds rs c3 sL ∗ bounds re c5 eL ∗ (bp ↦ₛ bs))
    _ _ hpc hrun hal rfl hx0 hx1 hx2 hx3 hx4 hx5 hx6 ?_ ?_)
  · unfold S; frame_perm
  · intro hz0 s1 p1 run1 al1 sp1 v1
    refine Sched.pre_eq ?_ (cepi s1 S (BitVec.truncate 64 (s0.readVReg128 8#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
      (memRegion (S + 176#64) 256 ∗
       memRegion (S + 432#64) 256 ∗
       ((S + 68#64) ↦₃₂ u68) ∗
       ((S + 104#64) ↦₃₂ u104) ∗
       ((S + 108#64) ↦₃₂ u108) ∗
       ((S + 140#64) ↦₃₂ u140) ∗
       ((S + 144#64) ↦₃₂ u144) ∗
       ((S + 148#64) ↦₃₂ u148) ∗
       ((S + 152#64) ↦₃₂ u152) ∗
       ((S + 156#64) ↦₃₂ u156) ∗
       ((S + 696#64) ↦₃₂ u696) ∗
       ((S + 700#64) ↦₃₂ u700) ∗
       ((S + 40#64) ↦₆₄ u40) ∗
       ((S + 48#64) ↦₆₄ u48) ∗
       ((S + 112#64) ↦₆₄ u112) ∗
       ((S + 120#64) ↦₆₄ u120) ∗
       ((S + 160#64) ↦₆₄ u160) ∗
       ((S + 168#64) ↦₆₄ u168) ∗
       memRegion S 16 ∗
       ((S + 64#64) ↦₃₂ u64) ∗
       memRegion (S + 128#64) 12 ∗
       ((S + 16#64) ↦₆₄ u16) ∗
       ((S + 24#64) ↦₆₄ u24) ∗
       ((S + 32#64) ↦₆₄ u32) ∗
       ((S + 56#64) ↦₆₄ u56) ∗
       ((S + 96#64) ↦₃₂ u96) ∗
       ((S + 72#64) ↦₃₂ u72) ∗
       ((S + 76#64) ↦₃₂ u76) ∗
       ((S + 80#64) ↦₃₂ u80) ∗
       ((S + 100#64) ↦₃₂ u100) ∗
       ((S + 84#64) ↦₃₂ u84) ∗
       ((S + 88#64) ↦₃₂ u88) ∗
       ((S + 92#64) ↦₃₂ u92) ∗
       KTab ∗
       bounds rs c3 sL ∗ bounds re c5 eL ∗
       (bp ↦ₛ bs) ∗
       (stp ↦₃₂ w0) ∗
       ((stp + 4#64) ↦₃₂ w1) ∗
       ((stp + 8#64) ↦₃₂ w2) ∗
       ((stp + 12#64) ↦₃₂ w3) ∗
       ((stp + 16#64) ↦₃₂ w4) ∗
       ((stp + 20#64) ↦₃₂ w5) ∗
       ((stp + 24#64) ↦₃₂ w6) ∗
       ((stp + 28#64) ↦₃₂ w7)) _ _ p1 run1 al1 sp1 ?_)
    · frame_perm
    intro sf pc run sp r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 vD vf
    refine SepWP.done pc run ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
    · simp only [chainWith]
      rw [enc32_cells8]
      rw [hz0, chainOut_zero, show bs = [] from List.eq_nil_of_length_eq_zero (by omega)]
      refine Entails.trans (Entails.of_eq ?_) (Entails.trans
        (sepConj_mono_left (Q := ((stp ↦₃₂ w0) ∗
       ((stp + 4#64) ↦₃₂ w1) ∗
       ((stp + 8#64) ↦₃₂ w2) ∗
       ((stp + 12#64) ↦₃₂ w3) ∗
       ((stp + 16#64) ↦₃₂ w4) ∗
       ((stp + 20#64) ↦₃₂ w5) ∗
       ((stp + 24#64) ↦₃₂ w6) ∗
       ((stp + 28#64) ↦₃₂ w7) ∗ (bp ↦ₛ []) ∗ bounds rs c3 sL ∗ bounds re c5 eL ∗ KTab))
          (closeFrame s0.sp u16 u24 u32 u40 u48 u56 u112 u120 u160 u168 (BitVec.truncate 64 (s0.readVReg128 8#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
            u64 u68 u72 u76 u80 u84 u88 u92 u96 u100 u104 u108 u140 u144 u148 u152 u156 u696 u700)) (Entails.of_eq ?_))
      · unfold S; frame_perm
      · frame_perm
    · rw [sp]; exact BitVec.sub_add_cancel _ _
    · exact ⟨r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29,Prod.ext (by rw [vD]; simp [calleeSavedVRegs,VRegFile.calleeSaved,State.readVReg128]) (vf.trans  (congrArg Prod.snd v1))⟩
  · intro hnz s1 p1 run1 al1 sp1 r12 r1 r3 r5 r23 r24 v1
    let init : Local := ⟨u68, u104, u108, u140, u144, u148, u152, u156, u696, u700, u40, u48, u112, u120, u160, u168⟩
    refine Sched.pre_eq ?_ (oloop hms hmc rs re bp c3 c5 w0 w1 w2 w3 w4 w5 w6 w7 bs sL eL len hbs hnS hnE hn
      (((S + 688#64) ↦₆₄ BitVec.truncate 64 (s0.readVReg128 8#5)) ∗
       ((S + 704#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
       ((S + 712#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
       ((S + 720#64) ↦₆₄ s0.readReg64 (.gpr 28#5)) ∗
       ((S + 728#64) ↦₆₄ s0.readReg64 (.gpr 27#5)) ∗
       ((S + 736#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗
       ((S + 744#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗
       ((S + 752#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗
       ((S + 760#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗
       ((S + 768#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
       ((S + 776#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
       ((S + 784#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
       ((S + 792#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗ memRegion S 16 ∗
       ((S + 64#64) ↦₃₂ u64) ∗
       memRegion (S + 128#64) 12 ∗ (stp ↦₃₂ w0) ∗
       ((stp + 4#64) ↦₃₂ w1) ∗
       ((stp + 8#64) ↦₃₂ w2) ∗
       ((stp + 12#64) ↦₃₂ w3) ∗
       ((stp + 16#64) ↦₃₂ w4) ∗
       ((stp + 20#64) ↦₃₂ w5) ∗
       ((stp + 24#64) ↦₃₂ w6) ∗
       ((stp + 28#64) ↦₃₂ w7))
      _ _ (len-1) 0 s1 init (by omega) p1 run1 al1 r12 r1 r3 r5
      r23 (by rw [r24,sp1]) ?_)
    · rw [sp1,chainOut_zero_app]; simp only [CMem,init]; frame_perm
    intro s2 p2 run2 al2 sp2 k u
    refine Sched.pre_eq ?_ (cepi s2 S (BitVec.truncate 64 (s0.readVReg128 8#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
      (memRegion S 16 ∗
       ((S + 64#64) ↦₃₂ u64) ∗
       memRegion (S + 128#64) 12 ∗
       CMem S bp c3 c5 (BitVec.ofNat 64 len) w0 w1 w2 w3 w4 w5 w6 w7 u ∗
        bounds rs c3 sL ∗ bounds re c5 eL ∗ (bp ↦ₛ chainOut [w0, w1, w2, w3, w4, w5, w6, w7] bs sL eL len) ∗
       (stp ↦₃₂ w0) ∗
       ((stp + 4#64) ↦₃₂ w1) ∗
       ((stp + 8#64) ↦₃₂ w2) ∗
       ((stp + 12#64) ↦₃₂ w3) ∗
       ((stp + 16#64) ↦₃₂ w4) ∗
       ((stp + 20#64) ↦₃₂ w5) ∗
       ((stp + 24#64) ↦₃₂ w6) ∗
       ((stp + 28#64) ↦₃₂ w7)) _ _ p2 run2 al2 (sp2.trans sp1) ?_)
    · simp only [CMem,sp1]; frame_perm
    intro sf pc run sp r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 vD vf
    refine SepWP.done pc run ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
    · simp only [chainWith]
      rw [enc32_cells8]
      refine Entails.trans (Entails.of_eq ?_) (Entails.trans
        (sepConj_mono_left (Q := ((stp ↦₃₂ w0) ∗
       ((stp + 4#64) ↦₃₂ w1) ∗
       ((stp + 8#64) ↦₃₂ w2) ∗
       ((stp + 12#64) ↦₃₂ w3) ∗
       ((stp + 16#64) ↦₃₂ w4) ∗
       ((stp + 20#64) ↦₃₂ w5) ∗
       ((stp + 24#64) ↦₃₂ w6) ∗
       ((stp + 28#64) ↦₃₂ w7) ∗ (bp ↦ₛ chainOut [w0, w1, w2, w3, w4, w5, w6, w7] bs sL eL len) ∗ bounds rs c3 sL ∗ bounds re c5 eL ∗ KTab))
          (closeFrame s0.sp bp c3 c5 u.v40 u.v48 (BitVec.ofNat 64 len) u.v112 u.v120 u.v160 u.v168 (BitVec.truncate 64 (s0.readVReg128 8#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
            u64 u.v68 w1 w2 w3 w5 w6 w7 w0 w4 u.v104 u.v108 u.v140 u.v144 u.v148 u.v152 u.v156 u.v696 u.v700)) (Entails.of_eq ?_))
      · simp only [CMem,S]; frame_perm
      · frame_perm
    · rw [sp]; exact BitVec.sub_add_cancel _ _
    · exact ⟨r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29,Prod.ext (by rw [vD]; simp [calleeSavedVRegs,VRegFile.calleeSaved,State.readVReg128]) (vf.trans (k.2.trans (congrArg Prod.snd v1)))⟩

theorem chain_ok (hms : MemsetOk) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x226968#64 chainSpec :=
  chain_with true true hms hmc

theorem chainOk : ChainOk := chain_ok

end Harness.Sha2.Chain32
