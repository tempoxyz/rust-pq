import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Trees
import Harness.Sha2.Fpk32Begin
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

set_option maxHeartbeats 30000000 in
theorem body (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (off : Nat)
    (g : Good d 32) (fit : off+9500 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224f18#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x5 : s.readReg64 (.gpr 5#5) = d.mdp)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length)
    (x24 : s.readReg64 (.gpr 24#5) = d.out)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x22502c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion s.sp 5168 ∗
       (d.out ↦ₛ result d) ∗
       (d.sigp ↦ₛ d.sig) ∗
       (d.mdp ↦ₛ d.md) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       ((d.ctx + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 1824 ∗
       Buf.spent off 9000 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 24 ∗
       ((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       memRegion (s.sp + 40#64) 4 ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 64#64) 88 ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       memRegion (s.sp + 168#64) 24 ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 208#64) 40 ∗
       ((s.sp + 248#64) ↦₆₄ 0#64) ∗
       ((s.sp + 256#64) ↦₆₄ 4#64) ∗
       ((s.sp + 264#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 272#64) 2216 ∗
       memRegion (s.sp + 2488#64) 140 ∗
       memRegion (s.sp + 2628#64) 140 ∗
       memRegion (s.sp + 2768#64) 2400 ∗
       memRegion d.out 32 ∗
       (d.sigp ↦ₛ d.sig) ∗
       (d.mdp ↦ₛ d.md) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       ((d.ctx + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 1824 ∗
       HeapAt off ∗ F) post := by
  have hk := g.km
  have hp := g.kp
  refine Harness.Sha2.Sched.pre_eq ?_ (beginTrees s d hms hmc off g (by omega)
    ((d.sigp ↦ₛ d.sig) ∗
       ((d.ctx + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ThashVals16.Tab2 ∗
       memRegion d.out 32 ∗
       F) target post hpc hrun hal x5 x6 x24 x25 x28 ?_)
  · frame_perm
  intro u up ur ua us ru cu dp cap extra top hv
  have range : off ≤ top ∧ top ≤ off+900 := by
    obtain ⟨_,_,_,_,⟨_,_,_⟩ | ⟨_,_,_⟩⟩ := hv <;> omega
  refine Harness.Sha2.Sched.pre_eq ?_ (trees u d hms hmc top dp g
    (memRegion (dp + BitVec.ofNat 64 (4*d.k)) (4*cap-4*d.k) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off) extra ∗
       (d.mdp ↦ₛ d.md) ∗
       F) target post up ur ua ru ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts t28 ct
  rw [us] at ts ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (reduceRoots t d hms hmc top g (by omega)
    ((dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((d.ctx + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       memRegion (dp + BitVec.ofNat 64 (4*d.k)) (4*cap-4*d.k) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off) extra ∗
       (d.mdp ↦ₛ d.md) ∗
       F) target post tp tr ta t28 ?_)
  · rw [ts]
  intro w wp wr wa ws cw
  rw [ts] at ws ⊢
  refine SepWP.weaken_pre ?_ (next w wp wr wa ws (cw.trans (ct.trans cu)))
  refine Mgf.ent1 (F := (memRegion s.sp 5168 ∗
       (d.sigp ↦ₛ d.sig) ∗
       (d.mdp ↦ₛ d.md) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       ((d.ctx + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       stackFrameAt s.sp 1824 ∗
       (d.out ↦ₛ result d) ∗
       Buf.spent top 8000 ∗
       F)) ?_
    (Shake.Fpk24.vec_free dp d.digits d.k cap off extra top d.dl hv) ?_
  · frame_perm
  refine Mgf.ent2 (by sep_focus) (Buf.prepend off top 8000 9000 range.1 (by omega)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Fpk32
