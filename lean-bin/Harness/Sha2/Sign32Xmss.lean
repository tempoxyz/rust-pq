import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32PathLoop
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.Kg32Top
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

set_option maxRecDepth 20000 in
set_option maxHeartbeats 24000000 in
theorem authenticate (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hsk : sk.length = 32) (hmsg : msg.length = 32) (hp : Nat) (hp0 : 0 < hp) (hh : hp ≤ 9)
    (ptr : BitVec 64) (off0 cap off : Nat) (hv : VIo off0 cap (pathSig pk sk msg layer tree kp 0).length off ptr) (hf : off0+10000 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x223458#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 kp)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 layer)
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp 0).length))
    (x26 : s.readReg64 (.gpr 26#5) = ptr)
    (next : ∀ (t : State) (ptr1 : BitVec 64) (off1 : Nat) (J : SepProp),
      off0 ≤ off1 → off1 ≤ off0+10000 → t.pc = 0x2234e4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp hp).length) →
      t.readReg64 (.gpr 26#5) = ptr1 →
      t.readReg64 (.gpr 21#5) = tree →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp → KeepRegsV [21#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 616#64) 32 ∗
       memRegion (s.sp + 4904#64) 24 ∗
       (ptr1 ↦ₛ (pathSig pk sk msg layer tree kp hp)) ∗
       HeapAt off1 ∗
       J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 616#64) 32 ∗
       VMo (s.sp + 4904#64) off0 cap ptr off (pathSig pk sk msg layer tree kp 0) ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp 0).length)) ∗ F) post := by
  refine pathFirst s hp hp0 hh (Bank s.sp pk sk ∗
       memRegion (s.sp + 616#64) 32 ∗
       VMo (s.sp + 4904#64) off0 cap ptr off (pathSig pk sk msg layer tree kp 0) ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp 0).length)) ∗ F) target post hpc hrun hal x20 ?_
  intro u up ur ua us uj uh ku
  refine Harness.Sha2.Sched.pre_eq ?_ (pathLoop hms hmc pk sk msg layer tree kp hsk hmsg hp hh off0 hf hp
    0 u ptr cap off (F) target post (by omega) hp0 hv up ur ua
    ((ku.1 29#5 (by decide)).trans x29) uj ((ku.1 21#5 (by decide)).trans x21) ((ku.1 27#5 (by decide)).trans x27) uh ((ku.1 25#5 (by decide)).trans x25) ((ku.1 26#5 (by decide)).trans x26) ?_)
  · rw [us];try frame_perm
  intro t cap1 ptr1 off1 hv1 tp tr ta ts tj tl tm kt
  have hx := pathLength pk sk msg layer tree kp hp hmsg
  obtain ⟨_,_,_,hc,hl,hh1,_⟩ := hv1
  refine SepWP.weaken_pre ?_ (next t ptr1 off1
    (memRegion (ptr1 + BitVec.ofNat 64 (pathSig pk sk msg layer tree kp hp).length) (cap1-(pathSig pk sk msg layer tree kp hp).length) ∗ memRegion (newPtr1 off0) (off1-off0-cap1))
    (by omega) (by omega) tp tr ta (ts.trans us) tl tm (((kt.1 21#5 (by decide)).trans (ku.1 21#5 (by decide))).trans x21)
    ((kt.1 20#5 (by decide)).trans uh)
    ((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kt)))
  rw [us,VMo]
  simp only [BitVec.add_assoc,BitVec.reduceAdd]
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 4904#64) (BitVec.ofNat 64 cap1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 4912#64) (ptr1)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 4920#64) (BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp hp).length))) ?_
  refine Entails.of_eq ?_
  rw [memRegion_split' (b := (s.sp + 4904#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 4912#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4912#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 4920#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  frame_perm

set_option maxRecDepth 22000 in
set_option maxHeartbeats 24000000 in
theorem xmssPhase (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hsk : sk.length = 32) (hmsg : msg.length = 32) (hp : Nat) (hp0 : 0 < hp) (hh : hp ≤ 9)
    (lo : Nat) (hf : lo+12000 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223378#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 layer)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 kp)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp)
    (next : ∀ (t : State) (ptr1 : BitVec 64) (off1 : Nat) (J : SepProp),
      lo ≤ off1 → off1 ≤ lo+12000 → t.pc = 0x2234e4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp hp).length) →
      t.readReg64 (.gpr 26#5) = ptr1 →
      t.readReg64 (.gpr 21#5) = tree →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp → KeepRegsV [21#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 616#64) 32 ∗
       memRegion (s.sp + 4904#64) 24 ∗
       (ptr1 ↦ₛ (pathSig pk sk msg layer tree kp hp)) ∗
       HeapAt off1 ∗
       J ∗
       memRegion (s.sp + 592#64) 24 ∗
       ((s.sp + 528#64) ↦ₛ msg) ∗
       memRegion (s.sp + 648#64) 4256 ∗
       memRegion (s.sp + 560#64) 8 ∗
       memRegion (s.sp + 568#64) 4 ∗
       memRegion (s.sp + 572#64) 4 ∗
       memRegion (s.sp + 576#64) 4 ∗
       memRegion (s.sp + 580#64) 4 ∗
       memRegion (s.sp + 584#64) 4 ∗
       ((s.sp + 216#64) ↦₆₄ (s.sp + 638#64)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 616#64) 4288 ∗
       memRegion (s.sp + 592#64) 24 ∗
       ((s.sp + 528#64) ↦ₛ msg) ∗
       HeapAt lo ∗
       memRegion (s.sp + 560#64) 8 ∗
       memRegion (s.sp + 568#64) 4 ∗
       memRegion (s.sp + 572#64) 4 ∗
       memRegion (s.sp + 576#64) 4 ∗
       memRegion (s.sp + 580#64) 4 ∗
       memRegion (s.sp + 584#64) 4 ∗
       ((s.sp + 216#64) ↦₆₄ (s.sp + 638#64)) ∗
       memRegion (s.sp + 4904#64) 24 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (wots hms hmc s pk sk msg layer tree kp lo hmsg hsk hf
    (F) target post hpc hrun hal x21 x27 x29 ?_)
  · frame_perm
  intro u off0 cap ptr off low high hv up ur ua us ul um ut ku
  have nilp : (pathSig pk sk msg layer tree kp 0) = (wotsBytes pk sk msg layer tree kp) := by simp [pathSig]
  rw [← nilp] at ul hv ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (authenticate hms hmc u pk sk msg layer tree kp hsk hmsg hp hp0 hh ptr
    off0 cap off hv (by omega) (memRegion (s.sp + 592#64) 24 ∗
       ((s.sp + 528#64) ↦ₛ msg) ∗
       memRegion (s.sp + 648#64) 4256 ∗
       memRegion (s.sp + 560#64) 8 ∗
       memRegion (s.sp + 568#64) 4 ∗
       memRegion (s.sp + 572#64) 4 ∗
       memRegion (s.sp + 576#64) 4 ∗
       memRegion (s.sp + 580#64) 4 ∗
       memRegion (s.sp + 584#64) 4 ∗
       ((s.sp + 216#64) ↦₆₄ (s.sp + 638#64)) ∗ memRegion (newPtr1 lo) (off0-lo) ∗ F) target post up ur ua
    ((ku.1 20#5 (by decide)).trans x20) ((ku.1 29#5 (by decide)).trans x29) ((ku.1 27#5 (by decide)).trans x27) ut ul um ?_)
  · rw [us,memRegion_split' (b := (s.sp + 616#64)) (N := 4288) (n := 32) (k := 4256)
      (b' := (s.sp + 648#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro t ptr1 off1 J hlo hhi tp tr ta ts tl tm tt th kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t ptr1 off1 (J ∗ memRegion (newPtr1 lo) (off0-lo))
    (by omega) (by omega) tp tr ta (ts.trans us) tl tm tt th
    ((KeepRegsV.mono (by decide) ku).trans kt))
  rw [us];frame_perm

end Harness.Sha2.Sign32
