import Harness.Sha2.Fpk24Code
import Harness.Sha2.Fpk24Seal
import Harness.Sha2.Forest
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.RootVec
import Harness.Sha2.SkBlocks24Body
import Harness.Sha2.Thash24Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg24 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.RootVec Harness.Sha2.SkBlocks24
arm64_proof_prelude

set_option maxHeartbeats 26000000 in
theorem reduceRoots (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (start : Nat)
    (g : Good d 24) (budget : start + 8200 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21e0d4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x21e270#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       (d.out ↦ₛ result d) ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp 1824 ∗
       Buf.spent start 8000 ∗
       memRegion s.sp 4880 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 16#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 24#64) ↦₆₄ d.out) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       ((s.sp + 2760#64) ↦ₛ roots d d.k) ∗
       memRegion (s.sp + 3600#64) 24 ∗
       memRegion (s.sp + 4240#64) 28 ∗
       memRegion d.out 24 ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp 1824 ∗
       HeapAt start ∗
       memRegion s.sp 16 ∗
       memRegion (s.sp + 40#64) 4 ∗
       memRegion (s.sp + 48#64) 2712 ∗
       memRegion (s.sp + 2760#64 + BitVec.ofNat 64 (24*d.k)) (840-24*d.k) ∗
       memRegion (s.sp + 3624#64) 616 ∗
       memRegion (s.sp + 4268#64) 612 ∗ F) post := by
  have hk := g.km
  refine Harness.Sha2.Sched.pre_eq ?_ (sealRoots s d hms hmc start g budget
    (memRegion s.sp 16 ∗
       memRegion (s.sp + 40#64) 4 ∗
       memRegion (s.sp + 48#64) 2712 ∗
       memRegion (s.sp + 2760#64 + BitVec.ofNat 64 (24*d.k)) (840-24*d.k) ∗
       memRegion (s.sp + 3624#64) 616 ∗
       memRegion (s.sp + 4268#64) 612 ∗
       F)
    target post hpc hrun hal x28 ?_)
  · try ac_rfl
  intro t tp tr ta ts ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts ct)
  rw [memRegion_split' (b := s.sp) (N := 4880) (n := 16) (k := 4864)
      (b' := (s.sp + 16#64)) rfl rfl (by decide),
    memRegion_split' (b := (s.sp + 16#64)) (N := 4864) (n := 8) (k := 4856)
      (b' := (s.sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 24#64)) (N := 4856) (n := 8) (k := 4848)
      (b' := (s.sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 4848) (n := 8) (k := 4840)
      (b' := (s.sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 40#64)) (N := 4840) (n := 4) (k := 4836)
      (b' := (s.sp + 44#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 44#64)) (N := 4836) (n := 4) (k := 4832)
      (b' := (s.sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 48#64)) (N := 4832) (n := 2712) (k := 2120)
      (b' := (s.sp + 2760#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 2760#64)) (N := 2120) (n := 840) (k := 1280)
      (b' := (s.sp + 3600#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3600#64)) (N := 1280) (n := 24) (k := 1256)
      (b' := (s.sp + 3624#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3624#64)) (N := 1256) (n := 616) (k := 640)
      (b' := (s.sp + 4240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4240#64)) (N := 640) (n := 28) (k := 612)
      (b' := (s.sp + 4268#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 16#64) (d.ctx)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 24#64) (d.out)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 32#64) (d.ap)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 44#64) (BitVec.ofNat 32 (d.k))) ?_
  refine Mgf.ent2 (by sep_focus) (Buf.release (s.sp + 2760#64) (roots d d.k) (24*d.k)
    840 (roots_len d _) (by omega) (by decide)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Fpk24
