import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Paths
import Harness.Sha2.Fpk32Leaves
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Release
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.C512
arm64_proof_prelude

theorem clearIndex (sp : BitVec 64) (d : Args) (g : Good d 32) :
    ((sp + 2488#64) ↦ₛ enc32 (indexes d d.a d.k)) ∗ ((sp + 2488#64 + BitVec.ofNat 64 (4*d.k)) ↦ₛ List.replicate (4*(35-d.k)) 0#8) ⊢
      memRegion (sp + 2488#64) 140 := by
  have hk := g.km
  refine Entails.trans (sepConj_mono_right (pointsToBytes_entails_memRegion _ _)) ?_
  rw [List.length_replicate,show 4*(35-d.k) = 140-4*d.k by omega]
  exact Buf.release _ _ _ _ (by rw [enc32_length,indexes_length]) (by omega) (by decide)

set_option maxHeartbeats 36000000 in
theorem buildRoots (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (dp : BitVec 64)
    (g : Good d 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2257ac#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Regs s d 0)
    (next : ∀ t : State, t.pc = 0x224e90#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       Adr d ∗
       (d.ctx ↦ₛ enc64 (seedSt512 d.pk)) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ((d.ctx + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (s.sp + 48#64) 2720 ∗
       ((s.sp + 2768#64) ↦ₛ roots d d.k) ∗
       memRegion (s.sp + 2768#64 + BitVec.ofNat 64 (32*d.k)) (1120-32*d.k) ∗
       memRegion (s.sp + 3888#64) 1280 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 64#64) 32 ∗
       ((s.sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 112#64) ↦₆₄ (rev64 d.tree >>> 56)) ∗
       ((s.sp + 120#64) ↦₆₄ (rev64 d.tree >>> 48)) ∗
       ((s.sp + 128#64) ↦₆₄ (rev64 d.tree >>> 40)) ∗
       memRegion (s.sp + 136#64) 8 ∗
       ((s.sp + 144#64) ↦₆₄ (rev64 d.tree >>> 32)) ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       ((s.sp + 168#64) ↦₆₄ (rev64 d.tree >>> 24)) ∗
       ((s.sp + 176#64) ↦₆₄ (rev64 d.tree >>> 16)) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 d.tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 (64*d.k)) ∗
       ((s.sp + 216#64) ↦₃₂ d.typ) ∗
       memRegion (s.sp + 220#64) 4 ∗
       ((s.sp + 224#64) ↦₃₂ d.layer) ∗
       memRegion (s.sp + 228#64) 4 ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 (32*(d.a+1))) ∗
       ((s.sp + 240#64) ↦₆₄ dp) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (s.sp + 2768#64) 1120 ∗
       ((s.sp + 248#64) ↦ₛ List.replicate 2240 0#8) ∗
       ((s.sp + 2488#64) ↦ₛ List.replicate 140 0#8) ∗
       ((s.sp + 2628#64) ↦ₛ List.replicate 140 0#8) ∗
       ((d.ctx + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       Adr d ∗
       (d.ctx ↦ₛ enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 3888#64) 1280 ∗ F) post := by
  have hk := g.km
  refine Harness.Sha2.Sched.pre_eq ?_ (buildLeaves s d hms hmc dp g
    (((s.sp + 32#64) ↦₆₄ d.ap) ∗
       Adr d ∗
       (d.ctx ↦ₛ enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 3888#64) 1280 ∗
       F) target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us u25 u28 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (paths u d hms hmc g
    (((d.ctx + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 800 ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (s.sp + BitVec.ofNat 64 (2768+32*d.k)) (32*(35-d.k)) ∗
       memRegion (s.sp + 248#64) 2240 ∗
       ((s.sp + 2488#64 + BitVec.ofNat 64 (4*d.k)) ↦ₛ List.replicate (4*(35-d.k)) 0#8) ∗
       ((s.sp + 2628#64) ↦ₛ enc32 (d.padded 1)) ∗
       F) target post up ur ua u25 u28 ?_)
  · rw [us,startRow,← end_counts _ _ 0,countersAt]
    frame_perm
  intro t tp tr ta ts t28 ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans us) t28 (ct.trans cu))
  rw [us,endRow,memRegion_split' (b := (s.sp + 48#64)) (N := 2720) (n := 200) (k := 2520)
      (b' := (s.sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 248#64)) (N := 2520) (n := 2240) (k := 280)
      (b' := (s.sp + 2488#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 2488#64)) (N := 280) (n := 140) (k := 140)
      (b' := (s.sp + 2628#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent2 (by sep_focus) (clearIndex s.sp d g) ?_
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length
    (a := (s.sp + 2628#64)) (show (enc32 (d.padded 1)).length = 140 by rw [enc32_length,g.padded_length])) ?_
  refine Entails.of_eq ?_
  rw [show 1120 - 32*d.k = 32*(35-d.k) by omega, BitVec.add_assoc s.sp 2768#64,
    ← BitVec.ofNat_add]
  ac_rfl

end Harness.Sha2.Fpk32
