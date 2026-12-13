import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Seal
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

set_option maxHeartbeats 26000000 in
theorem reduceRoots (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (start : Nat)
    (g : Good d 16) (budget : start + 8200 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216b68#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x2173e0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       (d.out ↦ₛ result d) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp 864 ∗
       Buf.spent start 8000 ∗
       memRegion s.sp 3680 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       ((s.sp + 3064#64) ↦ₛ roots d d.k) ∗
       memRegion (s.sp + 3624#64) 24 ∗
       memRegion (s.sp + 3648#64) 28 ∗
       memRegion d.out 16 ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp 864 ∗
       HeapAt start ∗
       memRegion s.sp 264 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 296#64) 20 ∗
       memRegion (s.sp + 320#64) 2744 ∗
       memRegion (s.sp + 3064#64 + BitVec.ofNat 64 (16*d.k)) (560-16*d.k) ∗
       memRegion (s.sp + 3676#64) 4 ∗ F) post := by
  have hk := g.km
  refine Harness.Sha2.Sched.pre_eq ?_ (sealRoots s d hms hmc start g budget
    (memRegion s.sp 264 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 296#64) 20 ∗
       memRegion (s.sp + 320#64) 2744 ∗
       memRegion (s.sp + 3064#64 + BitVec.ofNat 64 (16*d.k)) (560-16*d.k) ∗
       memRegion (s.sp + 3676#64) 4 ∗
       F)
    target post hpc hrun hal x28 x29 ?_)
  · try ac_rfl
  intro t tp tr ta ts ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts ct)
  rw [memRegion_split' (b := s.sp) (N := 3680) (n := 264) (k := 3416)
      (b' := (s.sp + 264#64)) rfl rfl (by decide),
    memRegion_split' (b := (s.sp + 264#64)) (N := 3416) (n := 8) (k := 3408)
      (b' := (s.sp + 272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 272#64)) (N := 3408) (n := 8) (k := 3400)
      (b' := (s.sp + 280#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 280#64)) (N := 3400) (n := 8) (k := 3392)
      (b' := (s.sp + 288#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 288#64)) (N := 3392) (n := 8) (k := 3384)
      (b' := (s.sp + 296#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 296#64)) (N := 3384) (n := 20) (k := 3364)
      (b' := (s.sp + 316#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 316#64)) (N := 3364) (n := 4) (k := 3360)
      (b' := (s.sp + 320#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 320#64)) (N := 3360) (n := 2744) (k := 616)
      (b' := (s.sp + 3064#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3064#64)) (N := 616) (n := 560) (k := 56)
      (b' := (s.sp + 3624#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3624#64)) (N := 56) (n := 24) (k := 32)
      (b' := (s.sp + 3648#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3648#64)) (N := 32) (n := 28) (k := 4)
      (b' := (s.sp + 3676#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 264#64) (d.out)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 272#64) (d.ctx)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 288#64) (d.ap)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 316#64) (BitVec.ofNat 32 (d.k))) ?_
  refine Mgf.ent2 (by sep_focus) (Buf.release (s.sp + 3064#64) (roots d d.k) (16*d.k)
    560 (roots_len d _) (by omega) (by decide)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Fpk16
