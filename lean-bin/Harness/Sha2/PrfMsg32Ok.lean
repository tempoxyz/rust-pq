import Harness.Sha2.PrfMsg32Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg32Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem frame (s0 : State) :
    stackFrameAt s0.sp 2384 =
      memRegion (s0.sp - 64#64) 8 ∗
       memRegion ((s0.sp - 64#64) + 16#64) 8 ∗
       memRegion ((s0.sp - 64#64) + 24#64) 8 ∗
       memRegion ((s0.sp - 64#64) + 32#64) 8 ∗
       memRegion ((s0.sp - 64#64) + 40#64) 8 ∗
       memRegion ((s0.sp - 64#64) + 48#64) 8 ∗
       memRegion ((s0.sp - 64#64) + 56#64) 8 ∗
       memRegion ((s0.sp - 64#64) + 8#64) 8 ∗
       memRegion (s0.sp - 736#64) 72 ∗
       memRegion ((s0.sp - 736#64) + 96#64) 576 ∗
       memRegion ((s0.sp - 736#64) + 72#64) 24 ∗
       stackFrameAt (s0.sp - 736#64) 1648 := by
  rw [show 2384 = 64 + (672+1648) by rfl, stackFrameAt_split s0.sp 64 (672+1648),
      stackFrameAt_split _ 672 1648, stackFrameAt_eq_memRegion _ 64, stackFrameAt_eq_memRegion _ 672,
      show BitVec.ofNat 64 64 = 64#64 by rfl,show BitVec.ofNat 64 672 = 672#64 by rfl,
      show s0.sp - 64#64 - 672#64 = s0.sp - 736#64 by bv_omega]
  rw [memRegion_split' (b := (s0.sp - 64#64)) (N := 64) (n := 8) (k := 56)
      (b' := ((s0.sp - 64#64) + 8#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s0.sp - 64#64) + 8#64)) (N := 56) (n := 8) (k := 48)
      (b' := ((s0.sp - 64#64) + 16#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 64#64) + 16#64)) (N := 48) (n := 8) (k := 40)
      (b' := ((s0.sp - 64#64) + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 64#64) + 24#64)) (N := 40) (n := 8) (k := 32)
      (b' := ((s0.sp - 64#64) + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 64#64) + 32#64)) (N := 32) (n := 8) (k := 24)
      (b' := ((s0.sp - 64#64) + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 64#64) + 40#64)) (N := 24) (n := 8) (k := 16)
      (b' := ((s0.sp - 64#64) + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 64#64) + 48#64)) (N := 16) (n := 8) (k := 8)
      (b' := ((s0.sp - 64#64) + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s0.sp - 736#64)) (N := 672) (n := 72) (k := 600)
      (b' := ((s0.sp - 736#64) + 72#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s0.sp - 736#64) + 72#64)) (N := 600) (n := 24) (k := 576)
      (b' := ((s0.sp - 736#64) + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  try frame_perm

/-- The linked SHA-2 message randomizer, with the two harness inputs at their
actual addresses. Only scratch space and the returned bytes are consumed. -/
def prfMsg32Spec : Arm64.Spec (BitVec 64 × BitVec 64 × List (BitVec 8) ×
    List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (out, pm, key, rand, msg, off) s0 =>
    ⌜s0.readReg64 .x0 = out ∧ s0.readReg64 .x1 = pm ∧
      s0.readReg64 .x2 = BitVec.ofNat 64 msg.length ∧ key.length = 32 ∧
      rand.length = 32 ∧ 0 < msg.length ∧ off+msg.length+2304 ≤ 0x1000000⌝ ∗
      C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (0x1244662#64 ↦ₛ key) ∗
       (0x12446c2#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       stackFrameAt s0.sp 2384 ∗
       memRegion out 32 ∗
       HeapAt off
  post := fun (out, pm, key, rand, msg, off) s0 _ =>
    C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (0x1244662#64 ↦ₛ key) ∗
       (0x12446c2#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       stackFrameAt s0.sp 2384 ∗
       (out ↦ₛ ((SF.digest (Spec.SHA512.compress (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)) (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 (rand ++ msg))))).take 32)) ∗
       Buf.spent off (msg.length+1152)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem prfMsg32_ok (hms : MemsetOk) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x223e64#64 prfMsg32Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out,pm,key,rand,msg,off⟩ R s0 hp hr hm ha
  simp only [prfMsg32Spec] at hm
  rw [sepConj_assoc,satisfies_pure_sepConj] at hm
  obtain ⟨⟨x0,x1,x2,hk,hra,hp0,hf⟩,mem⟩ := hm
  refine ⟨_,mem,?_⟩
  rw [frame]
  refine Harness.Sha2.Sched.pre_eq ?_ (enter s0 out pm msg
    (memRegion ((s0.sp - 64#64) + 8#64) 8 ∗
       memRegion (s0.sp - 736#64) 72 ∗
       memRegion ((s0.sp - 736#64) + 96#64) 576 ∗
       memRegion out 32 ∗
       (0x1244662#64 ↦ₛ key) ∗
       (0x12446c2#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt (s0.sp - 736#64) 1648 ∗
       HeapAt off) _ _ hp hr ha x0 x1 x2 ?_)
  · rw [show s0.sp - 64#64 - 672#64 = s0.sp - 736#64 by bv_omega,memRegion_split' (b := ((s0.sp - 736#64) + 72#64)) (N := 24) (n := 8) (k := 16)
      (b' := ((s0.sp - 736#64) + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := ((s0.sp - 736#64) + 80#64)) (N := 16) (n := 8) (k := 8)
      (b' := ((s0.sp - 736#64) + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm
  intro s sp sr sa ss lr r0 r1 r2 r3 r4 r22 r20 r19 ks
  refine Harness.Sha2.Sched.pre_eq ?_ (body s hms hmc out pm key rand msg off hk hra hp0 hf
    (Saved s0 ∗
       memRegion ((s0.sp - 64#64) + 8#64) 8) _ _ sp sr sa lr r0 r1 r2 r3 r4 r22 r20 r19 ?_)
  · rw [ss];frame_perm
  intro u up ur ua us ku
  rw [ss] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (leave u (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
    (memRegion ((s0.sp - 64#64) + 8#64) 8 ∗
       memRegion (s0.sp - 736#64) 72 ∗
       memRegion ((s0.sp - 736#64) + 96#64) 576 ∗
       (0x1244662#64 ↦ₛ key) ∗
       (0x12446c2#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt (s0.sp - 736#64) 1648 ∗
       (out ↦ₛ ((SF.digest (Spec.SHA512.compress (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)) (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 (rand ++ msg))))).take 32)) ∗
       memRegion ((s0.sp - 736#64) + 72#64) 24 ∗
       Buf.spent off (msg.length+1152)) _ up ur ua ?_)
  · rw [us,show (s0.sp - 736#64) + 672#64 = (s0.sp - 64#64) by bv_omega,
      show (s0.sp - 736#64) + 688#64 = ((s0.sp - 64#64) + 16#64) by bv_omega,
      show (s0.sp - 736#64) + 696#64 = ((s0.sp - 64#64) + 24#64) by bv_omega,
      show (s0.sp - 736#64) + 704#64 = ((s0.sp - 64#64) + 32#64) by bv_omega,
      show (s0.sp - 736#64) + 712#64 = ((s0.sp - 64#64) + 40#64) by bv_omega,
      show (s0.sp - 736#64) + 720#64 = ((s0.sp - 64#64) + 48#64) by bv_omega,
      show (s0.sp - 736#64) + 728#64 = ((s0.sp - 64#64) + 56#64) by bv_omega]
    unfold Saved;frame_perm
  intro t _ _ ts ⟨r29, r23, r22, r21, r20, r19⟩ kt
  have allK := (ks.trans ku).trans kt
  have ts0 : t.sp = s0.sp := by rw [ts,us]; bv_omega
  refine ⟨fun h => Satisfies.mono (sepConj_mono_left ?_) h,ts0,
    ⟨r19, r20, r21, r22, r23, (allK.1 24#5 (by decide)), (allK.1 25#5 (by decide)), (allK.1 26#5 (by decide)), (allK.1 27#5 (by decide)), (allK.1 28#5 (by decide)), r29,allK.2.2⟩⟩
  simp only [prfMsg32Spec]
  rw [us,show (s0.sp - 736#64) + 672#64 = (s0.sp - 64#64) by bv_omega,
      show (s0.sp - 736#64) + 688#64 = ((s0.sp - 64#64) + 16#64) by bv_omega,
      show (s0.sp - 736#64) + 696#64 = ((s0.sp - 64#64) + 24#64) by bv_omega,
      show (s0.sp - 736#64) + 704#64 = ((s0.sp - 64#64) + 32#64) by bv_omega,
      show (s0.sp - 736#64) + 712#64 = ((s0.sp - 64#64) + 40#64) by bv_omega,
      show (s0.sp - 736#64) + 720#64 = ((s0.sp - 64#64) + 48#64) by bv_omega,
      show (s0.sp - 736#64) + 728#64 = ((s0.sp - 64#64) + 56#64) by bv_omega,frame]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s0.sp - 64#64) (s0.readReg64 (.gpr 29#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 64#64) + 16#64) (s0.readReg64 (.gpr 30#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 64#64) + 24#64) (s0.readReg64 (.gpr 23#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 64#64) + 32#64) (s0.readReg64 (.gpr 22#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 64#64) + 40#64) (s0.readReg64 (.gpr 21#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 64#64) + 48#64) (s0.readReg64 (.gpr 20#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 64#64) + 56#64) (s0.readReg64 (.gpr 19#5))) ?_
  exact Entails.of_eq (by
    simp only [show s0.sp - 64#64 + 56#64 = s0.sp - 8#64 by bv_omega,
    show s0.sp - 64#64 + 40#64 = s0.sp - 24#64 by bv_omega,
    show s0.sp - 64#64 + 24#64 = s0.sp - 40#64 by bv_omega,
    show s0.sp - 736#64 + 56#64 = s0.sp - 680#64 by bv_omega,
    show s0.sp - 736#64 + 96#64 = s0.sp - 640#64 by bv_omega,
    show s0.sp - 64#64 + 32#64 = s0.sp - 32#64 by bv_omega,
    show s0.sp - 64#64 + 16#64 = s0.sp - 48#64 by bv_omega,
    show s0.sp - 64#64 + 48#64 = s0.sp - 16#64 by bv_omega,
    show s0.sp - 736#64 + 72#64 = s0.sp - 664#64 by bv_omega,
    show s0.sp - 64#64 + 8#64 = s0.sp - 56#64 by bv_omega]
    frame_perm)

end Harness.Sha2.PrfMsg32
