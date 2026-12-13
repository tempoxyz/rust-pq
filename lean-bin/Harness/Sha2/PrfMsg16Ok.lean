import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg16Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem frame (s0 : State) :
    stackFrameAt s0.sp 1760 =
      memRegion (s0.sp - 96#64) 8 ∗
       memRegion ((s0.sp - 96#64) + 8#64) 8 ∗
       memRegion ((s0.sp - 96#64) + 16#64) 8 ∗
       memRegion ((s0.sp - 96#64) + 24#64) 8 ∗
       memRegion ((s0.sp - 96#64) + 32#64) 8 ∗
       memRegion ((s0.sp - 96#64) + 40#64) 8 ∗
       memRegion ((s0.sp - 96#64) + 48#64) 8 ∗
       memRegion ((s0.sp - 96#64) + 56#64) 8 ∗
       memRegion ((s0.sp - 96#64) + 64#64) 8 ∗
       memRegion ((s0.sp - 96#64) + 72#64) 8 ∗
       memRegion ((s0.sp - 96#64) + 80#64) 8 ∗
       memRegion ((s0.sp - 96#64) + 88#64) 8 ∗
       memRegion (s0.sp - 1040#64) 56 ∗
       memRegion ((s0.sp - 1040#64) + 64#64) 24 ∗
       memRegion ((s0.sp - 1040#64) + 112#64) 832 ∗
       memRegion ((s0.sp - 1040#64) + 88#64) 24 ∗
       memRegion ((s0.sp - 1040#64) + 56#64) 8 ∗
       stackFrameAt (s0.sp - 1040#64) 720 := by
  rw [show 1760 = 96 + (944+720) by rfl, stackFrameAt_split s0.sp 96 (944+720),
      stackFrameAt_split _ 944 720, stackFrameAt_eq_memRegion _ 96, stackFrameAt_eq_memRegion _ 944,
      show BitVec.ofNat 64 96 = 96#64 by rfl,show BitVec.ofNat 64 944 = 944#64 by rfl,
      show s0.sp - 96#64 - 944#64 = s0.sp - 1040#64 by bv_omega]
  rw [memRegion_split' (b := (s0.sp - 96#64)) (N := 96) (n := 8) (k := 88)
      (b' := ((s0.sp - 96#64) + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s0.sp - 96#64) + 8#64)) (N := 88) (n := 8) (k := 80)
      (b' := ((s0.sp - 96#64) + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 96#64) + 16#64)) (N := 80) (n := 8) (k := 72)
      (b' := ((s0.sp - 96#64) + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 96#64) + 24#64)) (N := 72) (n := 8) (k := 64)
      (b' := ((s0.sp - 96#64) + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 96#64) + 32#64)) (N := 64) (n := 8) (k := 56)
      (b' := ((s0.sp - 96#64) + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 96#64) + 40#64)) (N := 56) (n := 8) (k := 48)
      (b' := ((s0.sp - 96#64) + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 96#64) + 48#64)) (N := 48) (n := 8) (k := 40)
      (b' := ((s0.sp - 96#64) + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 96#64) + 56#64)) (N := 40) (n := 8) (k := 32)
      (b' := ((s0.sp - 96#64) + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 96#64) + 64#64)) (N := 32) (n := 8) (k := 24)
      (b' := ((s0.sp - 96#64) + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 96#64) + 72#64)) (N := 24) (n := 8) (k := 16)
      (b' := ((s0.sp - 96#64) + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 96#64) + 80#64)) (N := 16) (n := 8) (k := 8)
      (b' := ((s0.sp - 96#64) + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s0.sp - 1040#64)) (N := 944) (n := 56) (k := 888)
      (b' := ((s0.sp - 1040#64) + 56#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s0.sp - 1040#64) + 56#64)) (N := 888) (n := 8) (k := 880)
      (b' := ((s0.sp - 1040#64) + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 1040#64) + 64#64)) (N := 880) (n := 24) (k := 856)
      (b' := ((s0.sp - 1040#64) + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 1040#64) + 88#64)) (N := 856) (n := 24) (k := 832)
      (b' := ((s0.sp - 1040#64) + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  try frame_perm

/-- The linked SHA-2 message randomizer, with the two harness inputs at their
actual addresses. Only scratch space and the returned bytes are consumed. -/
def prfMsg16Spec : Arm64.Spec (BitVec 64 × BitVec 64 × List (BitVec 8) ×
    List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (out, pm, key, rand, msg, off) s0 =>
    ⌜s0.readReg64 .x0 = out ∧ s0.readReg64 .x1 = pm ∧
      s0.readReg64 .x2 = BitVec.ofNat 64 msg.length ∧ key.length = 16 ∧
      rand.length = 16 ∧ 0 < msg.length ∧ off+msg.length+2304 ≤ 0x1000000⌝ ∗
      ShiftTables ∗ KTab ∗
       (0x1244652#64 ↦ₛ key) ∗
       (0x1244682#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       stackFrameAt s0.sp 1760 ∗
       memRegion out 16 ∗
       HeapAt off
  post := fun (out, pm, key, rand, msg, off) s0 _ =>
    ShiftTables ∗ KTab ∗
       (0x1244652#64 ↦ₛ key) ∗
       (0x1244682#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       stackFrameAt s0.sp 1760 ∗
       (out ↦ₛ ((SF256.digest (Spec.SHA256.compress (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x5c#8 key)) (lastBlock (SF256.sha256From (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x36#8 key)) 64 (rand ++ msg))))).take 16)) ∗
       Buf.spent off (msg.length+1152)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem prfMsg16_ok (hms : MemsetOk) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x215510#64 prfMsg16Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out,pm,key,rand,msg,off⟩ R s0 hp hr hm ha
  simp only [prfMsg16Spec] at hm
  rw [sepConj_assoc,satisfies_pure_sepConj] at hm
  obtain ⟨⟨x0,x1,x2,hk,hra,hp0,hf⟩,mem⟩ := hm
  refine ⟨_,mem,?_⟩
  rw [frame]
  refine Harness.Sha2.Sched.pre_eq ?_ (enter s0 out pm msg
    (memRegion (s0.sp - 1040#64) 56 ∗
       memRegion ((s0.sp - 1040#64) + 64#64) 24 ∗
       memRegion ((s0.sp - 1040#64) + 112#64) 832 ∗
       memRegion out 16 ∗
       (0x1244652#64 ↦ₛ key) ∗
       (0x1244682#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       ShiftTables ∗ KTab ∗
       stackFrameAt (s0.sp - 1040#64) 720 ∗
       HeapAt off) _ _ hp hr ha x0 x1 x2 ?_)
  · rw [show s0.sp - 96#64 - 944#64 = s0.sp - 1040#64 by bv_omega,memRegion_split' (b := ((s0.sp - 1040#64) + 88#64)) (N := 24) (n := 8) (k := 16)
      (b' := ((s0.sp - 1040#64) + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 1040#64) + 96#64)) (N := 16) (n := 8) (k := 8)
      (b' := ((s0.sp - 1040#64) + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
  intro s sp sr sa ss lr r0 r1 r2 r3 r4 r22 r21 ks
  refine Harness.Sha2.Sched.pre_eq ?_ (body s hms hmc out pm key rand msg off hk hra hp0 hf
    (Saved s0) _ _ sp sr sa lr r0 r1 r2 r3 r4 r22 r21 ?_)
  · rw [ss];frame_perm
  intro u up ur ua us ku
  rw [ss] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (leave u (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
    (memRegion (s0.sp - 1040#64) 56 ∗
       memRegion ((s0.sp - 1040#64) + 64#64) 24 ∗
       memRegion ((s0.sp - 1040#64) + 112#64) 832 ∗
       (((s0.sp - 1040#64) + 56#64) ↦₆₄ out) ∗
       (0x1244652#64 ↦ₛ key) ∗
       (0x1244682#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       ShiftTables ∗ KTab ∗
       stackFrameAt (s0.sp - 1040#64) 720 ∗
       (out ↦ₛ ((SF256.digest (Spec.SHA256.compress (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x5c#8 key)) (lastBlock (SF256.sha256From (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x36#8 key)) 64 (rand ++ msg))))).take 16)) ∗
       memRegion ((s0.sp - 1040#64) + 88#64) 24 ∗
       Buf.spent off (msg.length+1152)) _ up ur ua ?_)
  · rw [us,show (s0.sp - 1040#64) + 944#64 = (s0.sp - 96#64) by bv_omega,
      show (s0.sp - 1040#64) + 952#64 = ((s0.sp - 96#64) + 8#64) by bv_omega,
      show (s0.sp - 1040#64) + 960#64 = ((s0.sp - 96#64) + 16#64) by bv_omega,
      show (s0.sp - 1040#64) + 968#64 = ((s0.sp - 96#64) + 24#64) by bv_omega,
      show (s0.sp - 1040#64) + 976#64 = ((s0.sp - 96#64) + 32#64) by bv_omega,
      show (s0.sp - 1040#64) + 984#64 = ((s0.sp - 96#64) + 40#64) by bv_omega,
      show (s0.sp - 1040#64) + 992#64 = ((s0.sp - 96#64) + 48#64) by bv_omega,
      show (s0.sp - 1040#64) + 1000#64 = ((s0.sp - 96#64) + 56#64) by bv_omega,
      show (s0.sp - 1040#64) + 1008#64 = ((s0.sp - 96#64) + 64#64) by bv_omega,
      show (s0.sp - 1040#64) + 1016#64 = ((s0.sp - 96#64) + 72#64) by bv_omega,
      show (s0.sp - 1040#64) + 1024#64 = ((s0.sp - 96#64) + 80#64) by bv_omega,
      show (s0.sp - 1040#64) + 1032#64 = ((s0.sp - 96#64) + 88#64) by bv_omega]
    unfold Saved;frame_perm
  intro t _ _ ts ⟨r29, r28, r27, r26, r25, r24, r23, r22, r21, r20, r19⟩ kt

  have ts0 : t.sp = s0.sp := by rw [ts,us]; bv_omega
  refine ⟨fun h => Satisfies.mono (sepConj_mono_left ?_) h,ts0,
    ⟨r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29,kt.trans (ku.trans ks)⟩⟩
  simp only [prfMsg16Spec]
  rw [us,show (s0.sp - 1040#64) + 944#64 = (s0.sp - 96#64) by bv_omega,
      show (s0.sp - 1040#64) + 952#64 = ((s0.sp - 96#64) + 8#64) by bv_omega,
      show (s0.sp - 1040#64) + 960#64 = ((s0.sp - 96#64) + 16#64) by bv_omega,
      show (s0.sp - 1040#64) + 968#64 = ((s0.sp - 96#64) + 24#64) by bv_omega,
      show (s0.sp - 1040#64) + 976#64 = ((s0.sp - 96#64) + 32#64) by bv_omega,
      show (s0.sp - 1040#64) + 984#64 = ((s0.sp - 96#64) + 40#64) by bv_omega,
      show (s0.sp - 1040#64) + 992#64 = ((s0.sp - 96#64) + 48#64) by bv_omega,
      show (s0.sp - 1040#64) + 1000#64 = ((s0.sp - 96#64) + 56#64) by bv_omega,
      show (s0.sp - 1040#64) + 1008#64 = ((s0.sp - 96#64) + 64#64) by bv_omega,
      show (s0.sp - 1040#64) + 1016#64 = ((s0.sp - 96#64) + 72#64) by bv_omega,
      show (s0.sp - 1040#64) + 1024#64 = ((s0.sp - 96#64) + 80#64) by bv_omega,
      show (s0.sp - 1040#64) + 1032#64 = ((s0.sp - 96#64) + 88#64) by bv_omega,frame]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s0.sp - 96#64) (s0.readReg64 (.gpr 29#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 96#64) + 8#64) (s0.readReg64 (.gpr 30#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 96#64) + 16#64) (s0.readReg64 (.gpr 28#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 96#64) + 24#64) (s0.readReg64 (.gpr 27#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 96#64) + 32#64) (s0.readReg64 (.gpr 26#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 96#64) + 40#64) (s0.readReg64 (.gpr 25#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 96#64) + 48#64) (s0.readReg64 (.gpr 24#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 96#64) + 56#64) (s0.readReg64 (.gpr 23#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 96#64) + 64#64) (s0.readReg64 (.gpr 22#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 96#64) + 72#64) (s0.readReg64 (.gpr 21#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 96#64) + 80#64) (s0.readReg64 (.gpr 20#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 96#64) + 88#64) (s0.readReg64 (.gpr 19#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 1040#64) + 56#64) out) ?_
  exact Entails.of_eq (by
    simp only [show s0.sp - 96#64 + 72#64 = s0.sp - 24#64 by bv_omega,
    show s0.sp - 96#64 + 56#64 = s0.sp - 40#64 by bv_omega,
    show s0.sp - 96#64 + 40#64 = s0.sp - 56#64 by bv_omega,
    show s0.sp - 96#64 + 24#64 = s0.sp - 72#64 by bv_omega,
    show s0.sp - 96#64 + 88#64 = s0.sp - 8#64 by bv_omega,
    show s0.sp - 1040#64 + 112#64 = s0.sp - 928#64 by bv_omega,
    show s0.sp - 1040#64 + 64#64 = s0.sp - 976#64 by bv_omega,
    show s0.sp - 96#64 + 48#64 = s0.sp - 48#64 by bv_omega,
    show s0.sp - 96#64 + 32#64 = s0.sp - 64#64 by bv_omega,
    show s0.sp - 96#64 + 16#64 = s0.sp - 80#64 by bv_omega,
    show s0.sp - 96#64 + 80#64 = s0.sp - 16#64 by bv_omega,
    show s0.sp - 96#64 + 64#64 = s0.sp - 32#64 by bv_omega,
    show s0.sp - 1040#64 + 88#64 = s0.sp - 952#64 by bv_omega,
    show s0.sp - 1040#64 + 56#64 = s0.sp - 984#64 by bv_omega,
    show s0.sp - 96#64 + 8#64 = s0.sp - 88#64 by bv_omega]
    frame_perm)

end Harness.Sha2.PrfMsg16
