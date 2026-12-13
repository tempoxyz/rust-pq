import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Commit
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

set_option maxRecDepth 12000 in
theorem clearRootVec (d : Args) (start : Nat) (z : Block)
    (g : Good d 16) (ok : RootVec.Ok start 16 (16*d.k) z) (budget : start + 8200 ≤ 0x1000000) :
    area start (16*d.k) z (roots d d.k) ∗ Buf.spent z.top (16*d.k+1068) ⊢ Buf.spent start 8000 := by
  have hk := g.km
  have hp := g.kp
  have hu := ok.budget
  have h0 := ok.base
  have ht := ok.top
  have hl : 0 < 16*d.k := by omega
  have ht1 : z.top ≤ 0x1000000 := by omega
  have hh : z.top + (16*d.k+1068) ≤ start+8000 := by omega
  exact Entails.trans (sepConj_mono_left (RootVec.free _ ok hl (roots_len d _) ht1))
    (Buf.prepend start z.top (16*d.k+1068) 8000 (by omega) hh)

set_option maxHeartbeats 26000000 in
theorem commitVector (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (start : Nat) (z : Block)
    (g : Good d 16) (ok : RootVec.Ok start 16 (16*d.k) z) (budget : start + 8200 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216bc0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d d.k z)
    (next : ∀ t : State, t.pc = 0x2173e0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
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
       (d.out ↦ₛ result d) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp 864 ∗
       Buf.spent start 8000 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       live (s.sp + 3624#64) start (16*d.k) z (roots d d.k) ∗
       ((s.sp + 3640#64) ↦₆₄ BitVec.ofNat 64 (16*d.k)) ∗
       ((s.sp + 3064#64) ↦ₛ roots d d.k) ∗
       memRegion (s.sp + 3648#64) 28 ∗
       memRegion d.out 16 ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp 864 ∗ F) post := by
  have hk := g.km
  have hu := ok.budget
  refine Harness.Sha2.Sched.pre_eq ?_ (rootHash s d hms hmc z g (by omega)
    (((s.sp + 3064#64) ↦ₛ roots d d.k) ∗
       ((s.sp + 3624#64) ↦₆₄ BitVec.ofNat 64 z.cap) ∗
       ((s.sp + 3640#64) ↦₆₄ BitVec.ofNat 64 (16*d.k)) ∗
       memRegion (z.ptr + BitVec.ofNat 64 (16*d.k)) (z.cap-16*d.k) ∗
       memRegion (newPtr1 start) (z.base-start) ∗
       F) target post hpc hrun hal r ?_)
  · simp only [live,header,area,BitVec.add_assoc,BitVec.reduceAdd]
    ac_rfl
  intro t tp tr ta ts ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts ct)
  rw [memRegion_split' (b := (s.sp + 3624#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 3632#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3632#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 3640#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 3624#64) (BitVec.ofNat 64 z.cap)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 3632#64) (z.ptr)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 3640#64) (BitVec.ofNat 64 (16*d.k))) ?_
  refine Mgf.ent2 (by unfold area;sep_focus) (clearRootVec d start z g ok budget) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxHeartbeats 32000000 in
theorem sealRoots (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (start : Nat)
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
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       ((s.sp + 3064#64) ↦ₛ roots d d.k) ∗
       memRegion (s.sp + 3624#64) 24 ∗
       memRegion (s.sp + 3648#64) 28 ∗
       (d.out ↦ₛ result d) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp 864 ∗
       Buf.spent start 8000 ∗ F) post) :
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
       HeapAt start ∗ F) post := by
  have hk := g.km
  have se : stackFrameAt s.sp 864 = stackFrameAt s.sp 112 ∗ stackFrameAt (s.sp - 112#64) 752 :=
    stackFrameAt_split _ 112 752
  rw [se]
  refine Harness.Sha2.Sched.pre_eq ?_ (rootVector s d hmc start g (by omega)
    ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       memRegion (s.sp + 3648#64) 28 ∗
       memRegion d.out 16 ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt (s.sp - 112#64) 752 ∗
       F) target post hpc hrun hal x28 x29 ?_)
  · frame_perm
  intro u up ur ua us b ob ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (commitVector u d hms hmc start b g ob budget F
    target post up ur ua ru ?_)
  · rw [us,se,Packed];frame_perm
  · rw [us]
    intro t tp tr ta ts ct
    exact next t tp tr ta ts (ct.trans cu)

end Harness.Sha2.Fpk16
