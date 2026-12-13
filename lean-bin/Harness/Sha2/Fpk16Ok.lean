import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Flow
import Harness.Sha2.Fpk16Epi
import Harness.Sha2.Fpk16Enter
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.RootVec
import Harness.Sha2.SkBlocks16Body
import Harness.Sha2.Thash16Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.RootVec Harness.Sha2.SkBlocks16
arm64_proof_prelude


open Harness.Shake.Xmss16 (Saved)

/-- FIPS 205 Algorithm 17. The signature prefix need not have been produced by
the signer. All field limits and allocation bounds are part of the contract. -/
def fpk16Spec : Spec (Args × Nat) where
  pre := fun (d,off) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = d.out ∧
       s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 d.a ∧
       s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 d.k ∧
       s0.readReg64 (.gpr 3#5) = d.sigp ∧
       s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 d.sig.length ∧
       s0.readReg64 (.gpr 5#5) = d.mdp ∧
       s0.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length ∧
       s0.readReg64 (.gpr 7#5) = d.ctx ∧
       Good d 16 ∧
       off+9500 ≤ 0x1000000⌝ ∗
       memRegion d.out 16 ∗
       (d.sigp ↦ₛ d.sig) ∗
       (d.mdp ↦ₛ d.md) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s0.sp 4656 ∗
       HeapAt off ∗
       (s0.sp ↦₆₄ d.ap)
  post := fun (d,off) s0 _ =>
    (d.out ↦ₛ result d) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (d.mdp ↦ₛ d.md) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s0.sp 4656 ∗
       Buf.spent off 9000 ∗
       (s0.sp ↦₆₄ d.ap)

set_option maxHeartbeats 26000000 in
theorem fpk16_ok (hms : MemsetOk) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x2169bc#64 fpk16Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨d,off⟩ R s0 hp hr hm ha
  simp only [fpk16Spec] at hm
  rw [sepConj_assoc,satisfies_pure_sepConj] at hm
  obtain ⟨⟨x0,x1,x2,x3,x4,x5,x6,x7,g,fit⟩,mem⟩ := hm
  refine ⟨_,mem,?_⟩
  rw [allocStack]
  refine Harness.Sha2.Sched.pre_eq ?_ (enter s0 d g
    (memRegion d.out 16 ∗
       (d.sigp ↦ₛ d.sig) ∗
       (d.mdp ↦ₛ d.md) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt (s0.sp - 3792#64) 864 ∗
       HeapAt off) _ _ hp hr ha x0 x1 x2 x3 x4 x5 x6 x7 ?_)
  · frame_perm
  intro s sp sr sa hs t5 t6 t20 t26 t28 t29 cs
  refine Harness.Sha2.Sched.pre_eq ?_ (body s d hms hmc off g fit
    (Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) ∗
       ((s0.sp - 112#64) ↦₆₄ BitVec.truncate 64 (s0.readVReg128 8#5)) ∗
       (s0.sp ↦₆₄ d.ap)) _ _ sp sr sa t5 t6 t20 t26 t28 t29 ?_)
  · rw [hs];frame_perm
  intro u up ur ua us cu
  rw [hs] at us ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (finish s0 u
    ((d.out ↦ₛ result d) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (d.mdp ↦ₛ d.md) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt (s0.sp - 3792#64) 864 ∗
       Buf.spent off 9000 ∗
       (s0.sp ↦₆₄ d.ap) ∗
       memRegion (s0.sp - 3792#64) 3680 ∗
       (((s0.sp - 3792#64) + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length)) _ up ur ua us (cu.trans (congrArg Prod.snd cs)) ?_)
  · frame_perm
  intro t _ _ ts ct
  refine ⟨fun h => Satisfies.mono (sepConj_mono_left ?_) h,ts,ct⟩
  simp only [fpk16Spec]
  refine Entails.trans (sepConj_mono_left (Harness.Shake.Xmss16.saved_frame ..)) ?_
  rw [allocStack,memRegion_split' (b := (s0.sp - 3792#64)) (N := 3696) (n := 3680) (k := 16)
      (b' := ((s0.sp - 3792#64) + 3680#64)) rfl rfl (by decide),
    memRegion_split' (b := ((s0.sp - 3792#64) + 3680#64)) (N := 16) (n := 8) (k := 8)
      (b' := ((s0.sp - 3792#64) + 3688#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  have z : (s0.sp - 3792#64) + 3680#64 = s0.sp - 112#64 := by bv_omega
  rw [z]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s0.sp - 112#64) (BitVec.truncate 64 (s0.readVReg128 8#5))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion ((s0.sp - 3792#64) + 3688#64)
    (BitVec.ofNat 64 d.sig.length)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Fpk16
