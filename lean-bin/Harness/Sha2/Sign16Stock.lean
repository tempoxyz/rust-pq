import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Clear
import Harness.Sha2.Sign16Collect
import Harness.Sha2.Sign16Expand
import Harness.Sha2.Sign16Serialize
import Harness.Sha2.Kg16Specs
import Harness.Sha2.SkBlocks16Frame
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16
arm64_proof_prelude

set_option maxRecDepth 16000 in
set_option maxHeartbeats 28000000 in
theorem populate (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (layer kp : BitVec 32) (tree : BitVec 64) (sk : List (BitVec 8)) (hsk : sk.length = 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2145e4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 4848#64))
    (x24 : s.readReg64 (.gpr 24#5) = (s.sp + 4848#64))
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 layer)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 kp)
    (next : ∀ t : State, t.pc = 0x214b50#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [24#5, 26#5, 27#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 4848#64) ↦ₛ skIn layer tree kp sk) ∗
       ((s.sp + 7088#64) ↦ₛ List.replicate 2048 0#8) ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       ((s.sp + 216#64) ↦₆₄ tree) ∗
       ((s.sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 112#64) ↦₆₄ 0x3830282018100800#64) ∗
       ((s.sp + 120#64) ↦₆₄ 0xffffffffffffffff#64) ∗
       ((s.sp + 128#64) ↦₆₄ 0x0#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
       ((s.sp + 144#64) ↦₆₄ 0xfffffffffffffff0#64) ∗
       ((s.sp + 152#64) ↦₆₄ 0xffffffffffffffe8#64) ∗
       ((s.sp + 160#64) ↦₆₄ 0xffffffffffffffe0#64) ∗
       ((s.sp + 168#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
       ((s.sp + 176#64) ↦₆₄ 0xffffffffffffffd0#64) ∗
       ((s.sp + 184#64) ↦₆₄ 0xffffffffffffffc8#64) ∗
       ((s.sp + 296#64) ↦ₛ sk) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 4848#64) 4288 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       ((s.sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 112#64) ↦₆₄ 0x3830282018100800#64) ∗
       ((s.sp + 120#64) ↦₆₄ 0xffffffffffffffff#64) ∗
       ((s.sp + 128#64) ↦₆₄ 0x0#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
       ((s.sp + 144#64) ↦₆₄ 0xfffffffffffffff0#64) ∗
       ((s.sp + 152#64) ↦₆₄ 0xffffffffffffffe8#64) ∗
       ((s.sp + 160#64) ↦₆₄ 0xffffffffffffffe0#64) ∗
       ((s.sp + 168#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
       ((s.sp + 176#64) ↦₆₄ 0xffffffffffffffd0#64) ∗
       ((s.sp + 184#64) ↦₆₄ 0xffffffffffffffc8#64) ∗
       ((s.sp + 296#64) ↦ₛ sk) ∗ F) post := by
  refine clearBlocks hms s _ target post hpc hrun hal x19 x24 ?_
  intro u up ur ua us ku
  refine Harness.Sha2.Sched.pre_eq ?_ (expand u tree kp (SkBlocks16.Z (s.sp + 4848#64) 67 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       ((s.sp + 296#64) ↦ₛ sk) ∗ F)
    target post up ur ua ((ku.1 21#5 (by decide)).trans x21) ((ku.1 27#5 (by decide)).trans x27) ?_)
  · rw [us];frame_perm
  intro v vp vr va vs v20 v23 v22 v21 v25 v19 m0 m2 m3 m4 m5 m1 kv
  rw [us] at vs ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (collect v tree kp (SkBlocks16.Z (s.sp + 4848#64) 67 ∗
       ((s.sp + 216#64) ↦₆₄ tree) ∗
       ((s.sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 112#64) ↦₆₄ 0x3830282018100800#64) ∗
       ((s.sp + 120#64) ↦₆₄ 0xffffffffffffffff#64) ∗
       ((s.sp + 128#64) ↦₆₄ 0x0#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
       ((s.sp + 144#64) ↦₆₄ 0xfffffffffffffff0#64) ∗
       ((s.sp + 152#64) ↦₆₄ 0xffffffffffffffe8#64) ∗
       ((s.sp + 160#64) ↦₆₄ 0xffffffffffffffe0#64) ∗
       ((s.sp + 168#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
       ((s.sp + 176#64) ↦₆₄ 0xffffffffffffffd0#64) ∗
       ((s.sp + 184#64) ↦₆₄ 0xffffffffffffffc8#64) ∗
       ((s.sp + 296#64) ↦ₛ sk) ∗ F)
    target post vp vr va m0 m2 m3 m4 m5 m1 ?_)
  · rw [vs];frame_perm
  intro t q0 q1 q2 q3 q4 q5 q6 q7 tp tr ta ts tc lo6 lo0 lo2 lo4 kt
  rw [vs] at ts ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (serialize hms hmc layer kp tree sk hsk
    q0 q1 q2 q3 q4 q5 q6 q7 lo6 lo0 lo2 lo4 35 0 t (((s.sp + 7088#64) ↦ₛ List.replicate 2048 0#8) ∗
       ((s.sp + 216#64) ↦₆₄ tree) ∗
       ((s.sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 112#64) ↦₆₄ 0x3830282018100800#64) ∗
       ((s.sp + 120#64) ↦₆₄ 0xffffffffffffffff#64) ∗
       ((s.sp + 128#64) ↦₆₄ 0x0#64) ∗
       ((s.sp + 136#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
       ((s.sp + 144#64) ↦₆₄ 0xfffffffffffffff0#64) ∗
       ((s.sp + 152#64) ↦₆₄ 0xffffffffffffffe8#64) ∗
       ((s.sp + 160#64) ↦₆₄ 0xffffffffffffffe0#64) ∗
       ((s.sp + 168#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
       ((s.sp + 176#64) ↦₆₄ 0xffffffffffffffd0#64) ∗
       ((s.sp + 184#64) ↦₆₄ 0xffffffffffffffc8#64) ∗ F) target post rfl (by decide)
    tp tr ta
    ((kt.1 20#5 (by decide)).trans v20) ((kt.1 23#5 (by decide)).trans v23) ((kt.1 22#5 (by decide)).trans v22) ((kt.1 21#5 (by decide)).trans v21) ((kt.1 25#5 (by decide)).trans v25) ((kt.1 19#5 (by decide)).trans v19) (by rw [ts];exact ((((kt.1 24#5 (by decide)).trans (kv.1 24#5 (by decide))).trans (ku.1 24#5 (by decide))).trans x24)) ((((kt.1 26#5 (by decide)).trans (kv.1 26#5 (by decide))).trans (ku.1 26#5 (by decide))).trans x26) tc ?_)
  · rw [ts]
    have z : SkBlocks16.Z (s.sp + 4848#64) 67 = _ :=
      SkBlocks16.z67 (s.sp + 4848#64) (skBlk layer tree kp sk)
    rw [z]
    simp only [BitVec.add_assoc,BitVec.reduceAdd]
    show _ = _
    frame_perm
  intro y yp yr ya ys ky
  have kh : KeepRegsV [24#5, 26#5, 27#5] s y :=
    (KeepRegsV.mono (by decide) ku.toV).trans (kv.trans
      ((KeepRegsV.mono (by decide) kt).trans (KeepRegsV.mono (by decide) ky)))
  refine SepWP.weaken_pre ?_ (next y yp yr ya (ys.trans ts) kh)
  rw [ts]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 224#64) (q0)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 232#64) (q1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 240#64) (q2)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 248#64) (q3)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 256#64) (q4)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 264#64) (q5)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 272#64) (q6)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 280#64) (q7)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Sign16
