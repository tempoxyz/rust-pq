import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Decode
import Harness.Sha2.Fpk16Enter
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Frame
import Harness.Shake.Fpk24Body
import Harness.Shake.Xmss16Node
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


open Harness.Shake.Xmss16 (Saved)

set_option maxHeartbeats 32000000 in
theorem startTrees (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (off : Nat)
    (g : Good d 16) (heap : off + 20*d.k+20 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216be8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x5 : s.readReg64 (.gpr 5#5) = d.mdp)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x2174e8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      ∀ (dp : BitVec 64) (cap extra top : Nat), Shake.Fpk24.VecOk dp d.k cap off extra top →
      SepWP Harness.Text.textProg target t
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
       memRegion (dp + BitVec.ofNat 64 (4*d.k)) (4*cap-4*d.k) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off) extra ∗
       HeapAt top ∗
       (d.mdp ↦ₛ d.md) ∗
       stackFrameAt s.sp 112 ∗ F) post) :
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
       stackFrameAt s.sp 112 ∗
       (d.mdp ↦ₛ d.md) ∗
       HeapAt off ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 280#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 284#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),memRegion_four (s.sp + 280#64)]
  simp only [sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun w => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (decode s d hmc off w g heap
    (memRegion s.sp 264 ∗
       ((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       memRegion (s.sp + 284#64) 4 ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       memRegion (s.sp + 312#64) 4 ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion (s.sp + 320#64) 216 ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       memRegion (s.sp + 568#64) 2216 ∗
       memRegion (s.sp + 2784#64) 140 ∗
       memRegion (s.sp + 2924#64) 140 ∗
       memRegion (s.sp + 3064#64) 616 ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       F) target post hpc hrun hal x5 x6 x20 x26 x28 x29 ?_)
  · frame_perm
  intro u up ur ua us u26 u28 u19 u29 cu dp cap extra top hvec
  refine SepWP.weaken_pre ?_ (launch u d hms dp g
    ((dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (dp + BitVec.ofNat 64 (4*d.k)) (4*cap-4*d.k) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off) extra ∗
       HeapAt top ∗
       (d.mdp ↦ₛ d.md) ∗
       stackFrameAt s.sp 112 ∗
       memRegion (s.sp + 3064#64) 616 ∗
       ((s.sp + 3688#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       F) target post up ur ua u26 u28 u19 u29 ?_)
  · rw [us,memRegion_split' (b := (s.sp + 280#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 284#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),memRegion_split' (b := (s.sp + 560#64)) (N := 2224) (n := 8) (k := 2216)
      (b' := (s.sp + 568#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 544#64) (BitVec.ofNat 64 cap)) ?_
    refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 560#64) (BitVec.ofNat 64 d.k)) ?_
    refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 280#64) (BitVec.ofNat 32 (d.a))) ?_
    exact Entails.of_eq (by frame_perm)
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu) dp cap extra top hvec)
  rw [us];frame_perm

theorem allocStack (sp : BitVec 64) :
    stackFrameAt sp 4656 = stackFrameAt sp 96 ∗
      memRegion (sp - 3792#64) 3696 ∗ stackFrameAt (sp - 3792#64) 864 := by
  rw [show 4656 = 96 + (3696 + 864) from rfl,
      stackFrameAt_split sp 96 (3696+864),stackFrameAt_split _ 3696 864,
      stackFrameAt_eq_memRegion _ 3696]
  rw [show sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 3696 = sp - 3792#64 from by bv_omega]
  <;> try rfl

set_option maxHeartbeats 24000000 in
theorem beginTrees (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (off : Nat)
    (g : Good d 16) (heap : off + 20*d.k+20 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216be8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x5 : s.readReg64 (.gpr 5#5) = d.mdp)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 d.a)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x2174e8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      ∀ (dp : BitVec 64) (cap extra top : Nat), Shake.Fpk24.VecOk dp d.k cap off extra top →
      SepWP Harness.Text.textProg target t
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
       memRegion (dp + BitVec.ofNat 64 (4*d.k)) (4*cap-4*d.k) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off) extra ∗
       HeapAt top ∗
       (d.mdp ↦ₛ d.md) ∗
       stackFrameAt s.sp 864 ∗ F) post) :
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
       stackFrameAt s.sp 864 ∗
       (d.mdp ↦ₛ d.md) ∗
       HeapAt off ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗ F) post := by
  have se : stackFrameAt s.sp 864 = stackFrameAt s.sp 112 ∗ stackFrameAt (s.sp - 112#64) 752 :=
    stackFrameAt_split _ 112 752
  rw [se]
  refine Harness.Sha2.Sched.pre_eq ?_ (startTrees s d hms hmc off g heap
    (stackFrameAt (s.sp - 112#64) 752 ∗ F) target post hpc hrun hal x5 x6 x20 x26 x28 x29 ?_)
  · frame_perm
  intro t tp tr ta ts rt ct dp cap extra top hvec
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts rt ct dp cap extra top hvec)
  rw [se];frame_perm

end Harness.Sha2.Fpk16
