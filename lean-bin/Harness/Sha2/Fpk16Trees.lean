import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Reduce
import Harness.Sha2.Fpk16ParentAuth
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

set_option maxHeartbeats 32000000 in
theorem trees (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (start : Nat) (dp : BitVec 64)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2174e8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Regs s d 0)
    (next : ∀ t : State, t.pc = 0x216b68#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k → (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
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
       memRegion (s.sp + 3676#64) 4 ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 320#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 328#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 336#64) ↦₃₂ (be32 d.kp >>> 24)) ∗
       memRegion (s.sp + 340#64) 4 ∗
       ((s.sp + 344#64) ↦₃₂ (be32 d.kp >>> 16)) ∗
       memRegion (s.sp + 348#64) 4 ∗
       ((s.sp + 352#64) ↦₃₂ (be32 d.kp >>> 8)) ∗
       memRegion (s.sp + 356#64) 4 ∗
       ((s.sp + 360#64) ↦₆₄ (rev64 d.tree >>> 56)) ∗
       ((s.sp + 368#64) ↦₆₄ (rev64 d.tree >>> 48)) ∗
       memRegion (s.sp + 376#64) 8 ∗
       ((s.sp + 384#64) ↦₆₄ (rev64 d.tree >>> 40)) ∗
       memRegion (s.sp + 392#64) 8 ∗
       ((s.sp + 400#64) ↦₆₄ (rev64 d.tree >>> 32)) ∗
       memRegion (s.sp + 408#64) 8 ∗
       ((s.sp + 416#64) ↦₆₄ (rev64 d.tree >>> 24)) ∗
       ((s.sp + 424#64) ↦₆₄ (rev64 d.tree >>> 16)) ∗
       ((s.sp + 432#64) ↦₆₄ (rev64 d.tree >>> 8)) ∗
       memRegion (s.sp + 440#64) 8 ∗
       ((s.sp + 448#64) ↦₆₄ rev64 d.tree) ∗
       memRegion (s.sp + 456#64) 8 ∗
       ((s.sp + 464#64) ↦₃₂ d.typ) ∗
       memRegion (s.sp + 468#64) 12 ∗
       ((s.sp + 480#64) ↦₃₂ d.layer) ∗
       memRegion (s.sp + 484#64) 12 ∗
       ((s.sp + 496#64) ↦₆₄ BitVec.ofNat 64 (16*(d.a+1))) ∗
       memRegion (s.sp + 504#64) 8 ∗
       ((s.sp + 512#64) ↦₆₄ dp) ∗
       memRegion (s.sp + 520#64) 16 ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       memRegion s.sp 16 ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       memRegion (s.sp + 312#64) 4 ∗
       memRegion (s.sp + 16#64) 248 ∗
       memRegion (s.sp + 280#64) 8 ∗
       ((s.sp + 544#64) ↦ₛ List.replicate 2240 0#8) ∗
       ((s.sp + 2784#64) ↦ₛ List.replicate 140 0#8) ∗
       ((s.sp + 2924#64) ↦ₛ List.replicate 140 0#8) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       memRegion (s.sp + 3064#64) 616 ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       stackFrameAt s.sp 864 ∗
       (d.sigp ↦ₛ d.sig) ∗
       ((d.ctx + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       KTab ∗
       ThashVals16.Tab2 ∗
       memRegion d.out 16 ∗
       HeapAt start ∗ F) post := by
  have se : stackFrameAt s.sp 864 = stackFrameAt s.sp 816 ∗ stackFrameAt (s.sp - 816#64) 48 :=
    stackFrameAt_split _ 816 48
  rw [se,memRegion_split' (b := (s.sp + 3064#64)) (N := 616) (n := 560) (k := 56)
      (b' := (s.sp + 3624#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (buildLeaves s d hms hmc dp g
    (((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       memRegion s.sp 16 ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       memRegion (s.sp + 312#64) 4 ∗
       memRegion (s.sp + 3624#64) 56 ∗
       stackFrameAt (s.sp - 816#64) 48 ∗
       ThashVals16.Tab2 ∗
       memRegion d.out 16 ∗
       HeapAt start ∗
       F)
    target post hpc hrun hal r ?_)
  · frame_perm
  intro u up ur ua us u20 u26 u28 u29 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (Path.authenticate u d hms hmc dp g
    (memRegion s.sp 16 ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       memRegion (s.sp + 312#64) 4 ∗
       memRegion (s.sp + 3624#64) 56 ∗
       stackFrameAt (s.sp - 816#64) 48 ∗
       ThashVals16.Tab2 ∗
       memRegion d.out 16 ∗
       HeapAt start ∗
       F) target post up ur ua u20 u26 u28 u29 ?_)
  · rw [us] <;> try frame_perm
  intro t tp tr ta ts t28 t29 ct
  rw [us] at ts ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts t28 t29 (ct.trans (congrArg Prod.snd cu)))
  rw [se,memRegion_split' (b := (s.sp + 3624#64)) (N := 56) (n := 24) (k := 32)
      (b' := (s.sp + 3648#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 3648#64)) (N := 32) (n := 28) (k := 4)
      (b' := (s.sp + 3676#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := s.sp) (N := 264) (n := 16) (k := 248)
      (b' := (s.sp + 16#64)) rfl rfl (by decide),memRegion_split' (b := (s.sp + 296#64)) (N := 20) (n := 16) (k := 4)
      (b' := (s.sp + 312#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

end Harness.Sha2.Fpk16
