import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Commit
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.RootVec
import Harness.Sha2.SkBlocks32Body
import Harness.Sha2.Thash32Ok
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.RootVec Harness.Sha2.SkBlocks32
arm64_proof_prelude

set_option maxRecDepth 12000 in
theorem clearRootVec (d : Args) (start : Nat) (z : Block)
    (g : Good d 32) (ok : RootVec.Ok start 32 (32*d.k) z) (budget : start + 8200 ≤ 0x1000000) :
    area start (32*d.k) z (roots d d.k) ∗ Buf.spent z.top (32*d.k+1068) ⊢ Buf.spent start 8000 := by
  have hk := g.km
  have hp := g.kp
  have hu := ok.budget
  have h0 := ok.base
  have ht := ok.top
  have hl : 0 < 32*d.k := by omega
  have ht1 : z.top ≤ 0x1000000 := by omega
  have hh : z.top + (32*d.k+1068) ≤ start+8000 := by omega
  exact Entails.trans (sepConj_mono_left (RootVec.free _ ok hl (roots_len d _) ht1))
    (Buf.prepend start z.top (32*d.k+1068) 8000 (by omega) hh)

set_option maxHeartbeats 26000000 in
theorem commitVector (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (start : Nat) (z : Block)
    (g : Good d 32) (ok : RootVec.Ok start 32 (32*d.k) z) (budget : start + 8200 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224ef0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d d.k z)
    (next : ∀ t : State, t.pc = 0x22502c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 16#64) ↦₆₄ d.out) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       ((s.sp + 2768#64) ↦ₛ roots d d.k) ∗
       memRegion (s.sp + 3888#64) 24 ∗
       memRegion (s.sp + 4528#64) 28 ∗
       (d.out ↦ₛ result d) ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp 1824 ∗
       Buf.spent start 8000 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 16#64) ↦₆₄ d.out) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       live (s.sp + 3888#64) start (32*d.k) z (roots d d.k) ∗
       ((s.sp + 3904#64) ↦₆₄ BitVec.ofNat 64 (32*d.k)) ∗
       ((s.sp + 2768#64) ↦ₛ roots d d.k) ∗
       memRegion (s.sp + 4528#64) 28 ∗
       memRegion d.out 32 ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp 1824 ∗ F) post := by
  have hk := g.km
  have hu := ok.budget
  refine Harness.Sha2.Sched.pre_eq ?_ (rootHash s d hms hmc z g (by omega)
    (((s.sp + 2768#64) ↦ₛ roots d d.k) ∗
       ((s.sp + 3888#64) ↦₆₄ BitVec.ofNat 64 z.cap) ∗
       ((s.sp + 3904#64) ↦₆₄ BitVec.ofNat 64 (32*d.k)) ∗
       memRegion (z.ptr + BitVec.ofNat 64 (32*d.k)) (z.cap-32*d.k) ∗
       memRegion (newPtr1 start) (z.base-start) ∗
       F) target post hpc hrun hal r ?_)
  · simp only [live,header,area,BitVec.add_assoc,BitVec.reduceAdd]
    ac_rfl
  intro t tp tr ta ts ct
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts ct)
  rw [memRegion_split' (b := (s.sp + 3888#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 3896#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3896#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 3904#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 3888#64) (BitVec.ofNat 64 z.cap)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 3896#64) (z.ptr)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 3904#64) (BitVec.ofNat 64 (32*d.k))) ?_
  refine Mgf.ent2 (by unfold area;sep_focus) (clearRootVec d start z g ok budget) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxHeartbeats 32000000 in
theorem sealRoots (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (start : Nat)
    (g : Good d 32) (budget : start + 8200 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224e90#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x22502c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 16#64) ↦₆₄ d.out) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       ((s.sp + 2768#64) ↦ₛ roots d d.k) ∗
       memRegion (s.sp + 3888#64) 24 ∗
       memRegion (s.sp + 4528#64) 28 ∗
       (d.out ↦ₛ result d) ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp 1824 ∗
       Buf.spent start 8000 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 16#64) ↦₆₄ d.out) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       ((s.sp + 2768#64) ↦ₛ roots d d.k) ∗
       memRegion (s.sp + 3888#64) 24 ∗
       memRegion (s.sp + 4528#64) 28 ∗
       memRegion d.out 32 ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp 1824 ∗
       HeapAt start ∗ F) post := by
  have hk := g.km
  have se : stackFrameAt s.sp 1824 = stackFrameAt s.sp 112 ∗ stackFrameAt (s.sp - 112#64) 1712 :=
    stackFrameAt_split _ 112 1712
  rw [se]
  refine Harness.Sha2.Sched.pre_eq ?_ (rootVector s d hmc start g (by omega)
    ((d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       memRegion (s.sp + 4528#64) 28 ∗
       memRegion d.out 32 ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt (s.sp - 112#64) 1712 ∗
       F) target post hpc hrun hal x28 ?_)
  · frame_perm
  intro u up ur ua us b ob ru cu
  refine Harness.Sha2.Sched.pre_eq ?_ (commitVector u d hms hmc start b g ob budget F
    target post up ur ua ru ?_)
  · rw [us,se,Packed];frame_perm
  · rw [us]
    intro t tp tr ta ts ct
    exact next t tp tr ta ts (ct.trans cu)

end Harness.Sha2.Fpk32
