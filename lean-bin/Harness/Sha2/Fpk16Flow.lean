import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Trees
import Harness.Sha2.Fpk16Begin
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

set_option maxHeartbeats 30000000 in
theorem body (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (off : Nat)
    (g : Good d 16) (fit : off+9500 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216be8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x5 : s.readReg64 (.gpr 5#5) = d.mdp)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x2173e0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      SepWP Harness.Text.textProg target t
      (memRegion s.sp 3680 ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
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
       stackFrameAt s.sp 864 ∗
       Buf.spent off 9000 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 264 ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       memRegion (s.sp + 280#64) 8 ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       memRegion (s.sp + 312#64) 4 ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion (s.sp + 320#64) 216 ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 544#64) ↦₆₄ 0#64) ∗
       ((s.sp + 552#64) ↦₆₄ 4#64) ∗
       ((s.sp + 560#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 568#64) 2216 ∗
       memRegion (s.sp + 2784#64) 140 ∗
       memRegion (s.sp + 2924#64) 140 ∗
       memRegion (s.sp + 3064#64) 616 ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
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
       stackFrameAt s.sp 864 ∗
       HeapAt off ∗ F) post := by
  have hk := g.km
  have hp := g.kp
  refine Harness.Sha2.Sched.pre_eq ?_ (beginTrees s d hms hmc off g (by omega)
    ((d.sigp ↦ₛ d.sig) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       ThashVals16.Tab2 ∗
       memRegion d.out 16 ∗
       F) target post hpc hrun hal x5 x6 x20 x26 x28 x29 ?_)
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
  intro t tp tr ta ts t28 t29 ct
  rw [us] at ts ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (reduceRoots t d hms hmc top g (by omega)
    ((dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (dp + BitVec.ofNat 64 (4*d.k)) (4*cap-4*d.k) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off) extra ∗
       (d.mdp ↦ₛ d.md) ∗
       F) target post tp tr ta t28 t29 ?_)
  · rw [ts]
  intro w wp wr wa ws cw
  rw [ts] at ws ⊢
  refine SepWP.weaken_pre ?_ (next w wp wr wa ws ((congrArg Prod.snd cw).trans (ct.trans (congrArg Prod.snd cu))))
  refine Mgf.ent1 (F := (memRegion s.sp 3680 ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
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
       stackFrameAt s.sp 864 ∗
       (d.out ↦ₛ result d) ∗
       Buf.spent top 8000 ∗
       F)) ?_
    (Shake.Fpk24.vec_free dp d.digits d.k cap off extra top d.dl hv) ?_
  · frame_perm
  refine Mgf.ent2 (by sep_focus) (Buf.prepend off top 8000 9000 range.1 (by omega)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Fpk16
