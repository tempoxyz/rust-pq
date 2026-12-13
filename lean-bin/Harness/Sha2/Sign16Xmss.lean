import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16PathLoop
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors16Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.Kg16Top
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

set_option maxRecDepth 20000 in
set_option maxHeartbeats 24000000 in
theorem authenticate (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hsk : sk.length = 16) (hmsg : msg.length = 16) (hp : Nat) (hp0 : 0 < hp) (hh : hp ≤ 9)
    (ptr : BitVec 64) (off0 cap off : Nat) (hv : VIo off0 cap (pathSig pk sk msg layer tree kp 0).length off ptr) (hf : off0+10000 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x214cd0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 kp)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 layer)
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp 0).length))
    (next : ∀ (t : State) (ptr1 : BitVec 64) (off1 : Nat) (J : SepProp),
      off0 ≤ off1 → off1 ≤ off0+10000 → t.pc = 0x214d64#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp hp).length) →
      t.readReg64 (.gpr 23#5) = ptr1 →
      t.readReg64 (.gpr 21#5) = tree → KeepRegsV [19#5, 24#5, 26#5, 27#5] s t →
      SepWP Harness.Text.textProg target t
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 560#64) 16 ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       memRegion (s.sp + 4848#64) 24 ∗
       (ptr1 ↦ₛ (pathSig pk sk msg layer tree kp hp)) ∗
       HeapAt off1 ∗
       J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       Bank s.sp pk sk ∗
       memRegion (s.sp + 560#64) 16 ∗
       VMo (s.sp + 4848#64) off0 cap ptr off (pathSig pk sk msg layer tree kp 0) ∗
       ((s.sp + 4864#64) ↦₆₄ BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp 0).length)) ∗ F) post := by
  refine pathFirst s hp hp0 hh (Bank s.sp pk sk ∗
       memRegion (s.sp + 560#64) 16 ∗
       VMo (s.sp + 4848#64) off0 cap ptr off (pathSig pk sk msg layer tree kp 0) ∗
       ((s.sp + 4864#64) ↦₆₄ BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp 0).length)) ∗ F) target post hpc hrun hal  ?_
  intro u up ur ua us uj uh ku
  refine Harness.Sha2.Sched.pre_eq ?_ (pathLoop hms hmc pk sk msg layer tree kp hsk hmsg hp hh off0 hf hp
    0 u ptr cap off (((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ F) target post (by omega) hp0 hv up ur ua
    ((ku.1 27#5 (by decide)).trans x27) uj ((ku.1 21#5 (by decide)).trans x21) ((ku.1 26#5 (by decide)).trans x26) uh ((ku.1 28#5 (by decide)).trans x28) ?_)
  · rw [us];try frame_perm
  intro t cap1 ptr1 off1 hv1 tp tr ta ts tj tl tm kt
  have hx := pathLength pk sk msg layer tree kp hp hmsg
  obtain ⟨_,_,_,hc,hl,hh1,_⟩ := hv1
  refine SepWP.weaken_pre ?_ (next t ptr1 off1
    (memRegion (ptr1 + BitVec.ofNat 64 (pathSig pk sk msg layer tree kp hp).length) (cap1-(pathSig pk sk msg layer tree kp hp).length) ∗ memRegion (newPtr1 off0) (off1-off0-cap1))
    (by omega) (by omega) tp tr ta (ts.trans us) tl tm (((kt.1 21#5 (by decide)).trans (ku.1 21#5 (by decide))).trans x21)

    ((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kt)))
  rw [us,VMo]
  simp only [BitVec.add_assoc,BitVec.reduceAdd]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 4848#64) (BitVec.ofNat 64 cap1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 4856#64) (ptr1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 4864#64) (BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp hp).length))) ?_
  refine Entails.of_eq ?_
  rw [memRegion_split' (b := (s.sp + 4848#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 4856#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4856#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 4864#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

set_option maxRecDepth 22000 in
set_option maxHeartbeats 24000000 in
theorem xmssPhase (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hsk : sk.length = 16) (hmsg : msg.length = 16) (hp : Nat) (hp0 : 0 < hp) (hh : hp ≤ 9)
    (lo : Nat) (hf : lo+12000 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2145d8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 4848#64))
    (x24 : s.readReg64 (.gpr 24#5) = (s.sp + 4848#64))
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 layer)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 kp)
    (next : ∀ (t : State) (ptr1 : BitVec 64) (off1 : Nat) (J : SepProp),
      lo ≤ off1 → off1 ≤ lo+12000 → t.pc = 0x214d64#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp hp).length) →
      t.readReg64 (.gpr 23#5) = ptr1 →
      t.readReg64 (.gpr 21#5) = tree → KeepRegsV [19#5, 24#5, 26#5, 27#5] s t →
      SepWP Harness.Text.textProg target t
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 560#64) 16 ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       memRegion (s.sp + 4848#64) 24 ∗
       (ptr1 ↦ₛ (pathSig pk sk msg layer tree kp hp)) ∗
       HeapAt off1 ∗
       J ∗
       memRegion (s.sp + 536#64) 24 ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       memRegion (s.sp + 576#64) 4272 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 4872#64) 4264 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 560#64) 4288 ∗
       memRegion (s.sp + 536#64) 24 ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       HeapAt lo ∗
       memRegion (s.sp + 4848#64) 4288 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (wots hms hmc s pk sk msg layer tree kp lo hmsg hsk hf
    (((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ F) target post hpc hrun hal x19 x24 x21 x26 x27 ?_)
  · frame_perm
  intro u off0 cap ptr off low high hv up ur ua us ul um ut ku
  have nilp : (pathSig pk sk msg layer tree kp 0) = (wotsBytes pk sk msg layer tree kp) := by simp [pathSig]
  rw [← nilp] at ul hv ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (authenticate hms hmc u pk sk msg layer tree kp hsk hmsg hp hp0 hh ptr
    off0 cap off hv (by omega) (memRegion (s.sp + 536#64) 24 ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       memRegion (s.sp + 576#64) 4272 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 4872#64) 4264 ∗ memRegion (newPtr1 lo) (off0-lo) ∗ F) target post up ur ua
    ((ku.1 27#5 (by decide)).trans x27) ((ku.1 26#5 (by decide)).trans x26) ut ul ?_)
  · rw [us,memRegion_split' (b := (s.sp + 560#64)) (N := 4288) (n := 16) (k := 4272)
      (b' := (s.sp + 576#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro t ptr1 off1 J hlo hhi tp tr ta ts tl tm tt kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t ptr1 off1 (J ∗ memRegion (newPtr1 lo) (off0-lo))
    (by omega) (by omega) tp tr ta (ts.trans us) tl tm tt
    ((KeepRegsV.mono (by decide) ku).trans kt))
  rw [us];frame_perm

end Harness.Sha2.Sign16
