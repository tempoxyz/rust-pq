import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Vectors
import Harness.Sha2.Fpk16Zeros
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem launchFields (s : State) (d : Args)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217440#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.a+1))
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x2174e8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 320#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 328#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 336#64) ↦₃₂ (be32 d.kp >>> 24)) ∗
       ((s.sp + 344#64) ↦₃₂ (be32 d.kp >>> 16)) ∗
       ((s.sp + 352#64) ↦₃₂ (be32 d.kp >>> 8)) ∗
       ((s.sp + 360#64) ↦₆₄ (rev64 d.tree >>> 56)) ∗
       ((s.sp + 368#64) ↦₆₄ (rev64 d.tree >>> 48)) ∗
       ((s.sp + 384#64) ↦₆₄ (rev64 d.tree >>> 40)) ∗
       ((s.sp + 400#64) ↦₆₄ (rev64 d.tree >>> 32)) ∗
       ((s.sp + 416#64) ↦₆₄ (rev64 d.tree >>> 24)) ∗
       ((s.sp + 424#64) ↦₆₄ (rev64 d.tree >>> 16)) ∗
       ((s.sp + 432#64) ↦₆₄ (rev64 d.tree >>> 8)) ∗
       ((s.sp + 448#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 464#64) ↦₃₂ d.typ) ∗
       ((s.sp + 480#64) ↦₃₂ d.layer) ∗
       ((s.sp + 496#64) ↦₆₄ BitVec.ofNat 64 (16*(d.a+1))) ∗
       Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       memRegion (s.sp + 320#64) 8 ∗
       memRegion (s.sp + 328#64) 8 ∗
       memRegion (s.sp + 336#64) 4 ∗
       memRegion (s.sp + 344#64) 4 ∗
       memRegion (s.sp + 352#64) 4 ∗
       memRegion (s.sp + 360#64) 8 ∗
       memRegion (s.sp + 368#64) 8 ∗
       memRegion (s.sp + 384#64) 8 ∗
       memRegion (s.sp + 400#64) 8 ∗
       memRegion (s.sp + 416#64) 8 ∗
       memRegion (s.sp + 424#64) 8 ∗
       memRegion (s.sp + 432#64) 8 ∗
       memRegion (s.sp + 448#64) 8 ∗
       memRegion (s.sp + 464#64) 4 ∗
       memRegion (s.sp + 480#64) 4 ∗
       memRegion (s.sp + 496#64) 8 ∗
       Tables ∗ F) post := by
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z496 => ?_
  refine SepWP.exists_elim fun z480 => ?_
  refine SepWP.exists_elim fun z464 => ?_
  refine SepWP.exists_elim fun z448 => ?_
  refine SepWP.exists_elim fun z432 => ?_
  refine SepWP.exists_elim fun z424 => ?_
  refine SepWP.exists_elim fun z416 => ?_
  refine SepWP.exists_elim fun z400 => ?_
  refine SepWP.exists_elim fun z384 => ?_
  refine SepWP.exists_elim fun z368 => ?_
  refine SepWP.exists_elim fun z360 => ?_
  refine SepWP.exists_elim fun z352 => ?_
  refine SepWP.exists_elim fun z344 => ?_
  refine SepWP.exists_elim fun z336 => ?_
  refine SepWP.exists_elim fun z328 => ?_
  refine SepWP.exists_elim fun z320 => ?_
  exact vectors s d z320 z328 z360 z368 z384 z400 z416 z424 z432 z448 z496 z336 z344 z352 z464 z480 g F target post hpc hrun hal x26 x28 x19 x29 next

set_option maxHeartbeats 26000000 in
theorem configure (s : State) (d : Args) (hms : MemsetOk) (dp : BitVec 64)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217404#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.a+1))
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x2174e8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((s.sp + 512#64) ↦₆₄ dp) ∗
       ((s.sp + 544#64) ↦ₛ List.replicate 2240 0#8) ∗
       ((s.sp + 2784#64) ↦ₛ List.replicate 140 0#8) ∗
       ((s.sp + 2924#64) ↦ₛ List.replicate 140 0#8) ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       ((s.sp + 320#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 328#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 336#64) ↦₃₂ (be32 d.kp >>> 24)) ∗
       ((s.sp + 344#64) ↦₃₂ (be32 d.kp >>> 16)) ∗
       ((s.sp + 352#64) ↦₃₂ (be32 d.kp >>> 8)) ∗
       ((s.sp + 360#64) ↦₆₄ (rev64 d.tree >>> 56)) ∗
       ((s.sp + 368#64) ↦₆₄ (rev64 d.tree >>> 48)) ∗
       ((s.sp + 384#64) ↦₆₄ (rev64 d.tree >>> 40)) ∗
       ((s.sp + 400#64) ↦₆₄ (rev64 d.tree >>> 32)) ∗
       ((s.sp + 416#64) ↦₆₄ (rev64 d.tree >>> 24)) ∗
       ((s.sp + 424#64) ↦₆₄ (rev64 d.tree >>> 16)) ∗
       ((s.sp + 432#64) ↦₆₄ (rev64 d.tree >>> 8)) ∗
       ((s.sp + 448#64) ↦₆₄ rev64 d.tree) ∗
       ((s.sp + 464#64) ↦₃₂ d.typ) ∗
       ((s.sp + 480#64) ↦₃₂ d.layer) ∗
       ((s.sp + 496#64) ↦₆₄ BitVec.ofNat 64 (16*(d.a+1))) ∗
       Tables ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 512#64) 8 ∗
       memRegion (s.sp + 544#64) 8 ∗
       ((s.sp + 552#64) ↦₆₄ dp) ∗
       memRegion (s.sp + 560#64) 2224 ∗
       memRegion (s.sp + 2784#64) 140 ∗
       memRegion (s.sp + 2924#64) 140 ∗
       ((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       memRegion (s.sp + 320#64) 8 ∗
       memRegion (s.sp + 328#64) 8 ∗
       memRegion (s.sp + 336#64) 4 ∗
       memRegion (s.sp + 344#64) 4 ∗
       memRegion (s.sp + 352#64) 4 ∗
       memRegion (s.sp + 360#64) 8 ∗
       memRegion (s.sp + 368#64) 8 ∗
       memRegion (s.sp + 384#64) 8 ∗
       memRegion (s.sp + 400#64) 8 ∗
       memRegion (s.sp + 416#64) 8 ∗
       memRegion (s.sp + 424#64) 8 ∗
       memRegion (s.sp + 432#64) 8 ∗
       memRegion (s.sp + 448#64) 8 ∗
       memRegion (s.sp + 464#64) 4 ∗
       memRegion (s.sp + 480#64) 4 ∗
       memRegion (s.sp + 496#64) 8 ∗
       Tables ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (zeros s d hms dp
    (((s.sp + 288#64) ↦₆₄ d.ap) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       memRegion (s.sp + 320#64) 8 ∗
       memRegion (s.sp + 328#64) 8 ∗
       memRegion (s.sp + 336#64) 4 ∗
       memRegion (s.sp + 344#64) 4 ∗
       memRegion (s.sp + 352#64) 4 ∗
       memRegion (s.sp + 360#64) 8 ∗
       memRegion (s.sp + 368#64) 8 ∗
       memRegion (s.sp + 384#64) 8 ∗
       memRegion (s.sp + 400#64) 8 ∗
       memRegion (s.sp + 416#64) 8 ∗
       memRegion (s.sp + 424#64) 8 ∗
       memRegion (s.sp + 432#64) 8 ∗
       memRegion (s.sp + 448#64) 8 ∗
       memRegion (s.sp + 464#64) 4 ∗
       memRegion (s.sp + 480#64) 4 ∗
       memRegion (s.sp + 496#64) 8 ∗
       Tables ∗
       F) target post hpc hrun hal x26 x28 x19 x29 ?_)
  · frame_perm
  intro u up ur ua us u26 u28 u19 u29 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (launchFields u d g
     (((s.sp + 512#64) ↦₆₄ dp) ∗
       ((s.sp + 544#64) ↦ₛ List.replicate 2240 0#8) ∗
       ((s.sp + 2784#64) ↦ₛ List.replicate 140 0#8) ∗
       ((s.sp + 2924#64) ↦ₛ List.replicate 140 0#8) ∗
       F) target post up ur ua u26 u28 u19 u29 ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu))
  rw [us];frame_perm

set_option maxHeartbeats 32000000 in
theorem launch (s : State) (d : Args) (hms : MemsetOk) (dp : BitVec 64)
    (g : Good d 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217404#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (d.a+1))
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x2174e8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d 0 → calleeSavedVRegs t = calleeSavedVRegs s →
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
       Tables ∗ F) post) :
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
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       memRegion (s.sp + 544#64) 8 ∗
       ((s.sp + 552#64) ↦₆₄ dp) ∗
       memRegion (s.sp + 560#64) 2224 ∗
       memRegion (s.sp + 2784#64) 140 ∗
       memRegion (s.sp + 2924#64) 140 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 320#64)) (N := 216) (n := 8) (k := 208)
      (b' := (s.sp + 328#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 328#64)) (N := 208) (n := 8) (k := 200)
      (b' := (s.sp + 336#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 336#64)) (N := 200) (n := 4) (k := 196)
      (b' := (s.sp + 340#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 340#64)) (N := 196) (n := 4) (k := 192)
      (b' := (s.sp + 344#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 344#64)) (N := 192) (n := 4) (k := 188)
      (b' := (s.sp + 348#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 348#64)) (N := 188) (n := 4) (k := 184)
      (b' := (s.sp + 352#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 352#64)) (N := 184) (n := 4) (k := 180)
      (b' := (s.sp + 356#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 356#64)) (N := 180) (n := 4) (k := 176)
      (b' := (s.sp + 360#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 360#64)) (N := 176) (n := 8) (k := 168)
      (b' := (s.sp + 368#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 368#64)) (N := 168) (n := 8) (k := 160)
      (b' := (s.sp + 376#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 376#64)) (N := 160) (n := 8) (k := 152)
      (b' := (s.sp + 384#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 384#64)) (N := 152) (n := 8) (k := 144)
      (b' := (s.sp + 392#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 392#64)) (N := 144) (n := 8) (k := 136)
      (b' := (s.sp + 400#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 400#64)) (N := 136) (n := 8) (k := 128)
      (b' := (s.sp + 408#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 408#64)) (N := 128) (n := 8) (k := 120)
      (b' := (s.sp + 416#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 416#64)) (N := 120) (n := 8) (k := 112)
      (b' := (s.sp + 424#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 424#64)) (N := 112) (n := 8) (k := 104)
      (b' := (s.sp + 432#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 432#64)) (N := 104) (n := 8) (k := 96)
      (b' := (s.sp + 440#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 440#64)) (N := 96) (n := 8) (k := 88)
      (b' := (s.sp + 448#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 448#64)) (N := 88) (n := 8) (k := 80)
      (b' := (s.sp + 456#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 456#64)) (N := 80) (n := 8) (k := 72)
      (b' := (s.sp + 464#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 464#64)) (N := 72) (n := 4) (k := 68)
      (b' := (s.sp + 468#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 468#64)) (N := 68) (n := 12) (k := 56)
      (b' := (s.sp + 480#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 480#64)) (N := 56) (n := 4) (k := 52)
      (b' := (s.sp + 484#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 484#64)) (N := 52) (n := 12) (k := 40)
      (b' := (s.sp + 496#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 496#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 504#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 504#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 512#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 512#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 520#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (configure s d hms dp g
    (((s.sp + 264#64) ↦₆₄ d.out) ∗
       ((s.sp + 272#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 296#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       ((s.sp + 304#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 316#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       ((s.sp + 536#64) ↦₆₄ d.sigp) ∗
       memRegion s.sp 264 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 312#64) 4 ∗
       memRegion (s.sp + 340#64) 4 ∗
       memRegion (s.sp + 348#64) 4 ∗
       memRegion (s.sp + 356#64) 4 ∗
       memRegion (s.sp + 376#64) 8 ∗
       memRegion (s.sp + 392#64) 8 ∗
       memRegion (s.sp + 408#64) 8 ∗
       memRegion (s.sp + 440#64) 8 ∗
       memRegion (s.sp + 456#64) 8 ∗
       memRegion (s.sp + 468#64) 12 ∗
       memRegion (s.sp + 484#64) 12 ∗
       memRegion (s.sp + 504#64) 8 ∗
       memRegion (s.sp + 520#64) 16 ∗
       F) target post hpc hrun hal x26 x28 x19 x29 ?_)
  · frame_perm
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts rt ct)
  rw [memRegion_split' (b := s.sp) (N := 264) (n := 16) (k := 248) (b' := s.sp + 16#64) rfl rfl (by decide)]
  frame_perm

end Harness.Sha2.Fpk16
