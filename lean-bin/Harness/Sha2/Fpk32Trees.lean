import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Reduce
import Harness.Sha2.Fpk32Root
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

set_option maxHeartbeats 32000000 in
theorem trees (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (start : Nat) (dp : BitVec 64)
    (g : Good d 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2257ac#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Regs s d 0)
    (next : ∀ t : State, t.pc = 0x224e90#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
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
       memRegion d.out 32 ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       stackFrameAt s.sp 1824 ∗
       HeapAt start ∗
       memRegion s.sp 16 ∗
       memRegion (s.sp + 40#64) 4 ∗
       memRegion (s.sp + 48#64) 2720 ∗
       memRegion (s.sp + 2768#64 + BitVec.ofNat 64 (32*d.k)) (1120-32*d.k) ∗
       memRegion (s.sp + 3912#64) 616 ∗
       memRegion (s.sp + 4556#64) 612 ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((d.ctx + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 48#64) 8 ∗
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
       ((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ d.out) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       memRegion (s.sp + 40#64) 4 ∗
       ((s.sp + 248#64) ↦ₛ List.replicate 2240 0#8) ∗
       ((s.sp + 2488#64) ↦ₛ List.replicate 140 0#8) ∗
       ((s.sp + 2628#64) ↦ₛ List.replicate 140 0#8) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       memRegion (s.sp + 2768#64) 2400 ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       stackFrameAt s.sp 1824 ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((d.ctx + 96#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       (d.ctx ↦ₛ C512.enc64 (seedSt512 d.pk)) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       ThashVals16.Tab2 ∗
       memRegion d.out 32 ∗
       HeapAt start ∗ F) post := by
  have se : stackFrameAt s.sp 1824 = stackFrameAt s.sp 800 ∗ stackFrameAt (s.sp - 800#64) 1024 :=
    stackFrameAt_split _ 800 1024
  rw [se,memRegion_split' (b := (s.sp + 2768#64)) (N := 2400) (n := 1120) (k := 1280)
      (b' := (s.sp + 3888#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (buildRoots s d hms hmc dp g
    (memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ d.out) ∗
       memRegion (s.sp + 40#64) 4 ∗
       stackFrameAt (s.sp - 800#64) 1024 ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       memRegion d.out 32 ∗
       HeapAt start ∗
       F)
    target post hpc hrun hal r ?_)
  · unfold Adr;frame_perm
  intro t tp tr ta ts t28 ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts t28 ct)
  rw [se,memRegion_split' (b := (s.sp + 3888#64)) (N := 1280) (n := 24) (k := 1256)
      (b' := (s.sp + 3912#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3912#64)) (N := 1256) (n := 616) (k := 640)
      (b' := (s.sp + 4528#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4528#64)) (N := 640) (n := 28) (k := 612)
      (b' := (s.sp + 4556#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  unfold Adr
  frame_perm

end Harness.Sha2.Fpk32
