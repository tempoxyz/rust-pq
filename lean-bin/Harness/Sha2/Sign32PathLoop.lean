import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32PathNext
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 24000000 in
theorem pathStep (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hsk : sk.length = 32) (hmsg : msg.length = 32) (hp j : Nat) (hh : hp ≤ 9) (hj : j < hp)
    (ptr : BitVec 64) (off0 cap off : Nat) (hv : VIo off0 cap (pathSig pk sk msg layer tree kp j).length off ptr) (hf : off0+10000 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x223460#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 kp)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j)
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 layer)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp j).length))
    (x26 : s.readReg64 (.gpr 26#5) = ptr)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (pathSig pk sk msg layer tree kp (j+1)).length off1 ptr1 → t.pc = (if j+1=hp then 0x2234e4#64 else 0x223460#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 ((j+1)) →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp (j+1)).length) →
      t.readReg64 (.gpr 26#5) = ptr1 → KeepRegsV [20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 616#64) 32 ∗
       VMo (s.sp + 4904#64) off0 cap1 ptr1 off1 (pathSig pk sk msg layer tree kp (j+1)) ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp (j+1)).length)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 616#64) 32 ∗
       VMo (s.sp + 4904#64) off0 cap ptr off (pathSig pk sk msg layer tree kp j) ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp j).length)) ∗ F) post := by
  have room : off0+4*((pathSig pk sk msg layer tree kp j).length+32) ≤ 0x1000000 := by
    rw [pathLength pk sk msg layer tree kp j hmsg];omega
  refine Harness.Sha2.Sched.pre_eq ?_ (computeNode hms hmc s pk sk layer tree kp j hsk (by omega)
    (VMo (s.sp + 4904#64) off0 cap ptr off (pathSig pk sk msg layer tree kp j) ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp j).length)) ∗ F) target post hpc hrun hal x29 x19 x21 x27 ?_)
  · frame_perm
  intro u up ur ua us ku
  refine Harness.Sha2.Sched.pre_eq ?_ (pushPath hmc u ptr off0 cap off (pathSig pk sk msg layer tree kp j) hv room
    (authNode pk sk layer tree kp j) (authLength ..) (s.sp + 616#64) (by rw [us]) (((s.sp + 256#64) ↦ₛ sk) ∗
       ((s.sp + 472#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 376#64) ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       RoX ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 112) (20480 - 112) ∗ F)
    target post up ur ua ((ku.1 25#5 (by decide)).trans x25) ((ku.1 26#5 (by decide)).trans x26) ?_)
  · rw [us,Bank,splitWork s.sp 112 (by decide)];frame_perm
  intro v cap1 ptr1 off1 hv1 vp vr va vs vl vm kv
  refine Harness.Sha2.Sched.pre_eq ?_ (pathNext v hp j (pathSig pk sk msg layer tree kp j).length hh hj
    (VMo (s.sp + 4904#64) off0 cap1 ptr1 off1 (pathSig pk sk msg layer tree kp (j+1)) ∗
       Bank s.sp pk sk ∗
       ((s.sp + 616#64) ↦ₛ (authNode pk sk layer tree kp j)) ∗ F) target post vp vr va
    (((kv.1 19#5 (by decide)).trans (ku.1 19#5 (by decide))).trans x19) (((kv.1 20#5 (by decide)).trans (ku.1 20#5 (by decide))).trans x20) vl ?_)
  · rw [vs,us,pathAdd,Bank,splitWork s.sp 112 (by decide)];frame_perm
  intro t tp tr ta ts tj tl kt
  have inc : (pathSig pk sk msg layer tree kp (j+1)).length = (pathSig pk sk msg layer tree kp j).length+32 := by
    rw [pathAdd,List.length_append,authLength]
  refine SepWP.weaken_pre ?_ (next t cap1 ptr1 off1 (by rw [inc];exact hv1) tp tr ta (ts.trans (vs.trans us))
    tj (by rw [inc];exact tl) ((kt.1 26#5 (by decide)).trans vm)
    (((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kv)).trans (KeepRegsV.mono (by decide) kt)))
  rw [vs,us,inc]
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 616#64))
    (authLength pk sk layer tree kp j)) ?_
  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem pathLoop (hms : MemsetOk) (hmc : MemcpyOk)
    (pk sk msg : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hsk : sk.length = 32) (hmsg : msg.length = 32) (hp : Nat) (hh : hp ≤ 9)
    (off0 : Nat) (hf : off0+10000 ≤ 0x1000000) (r : Nat) :
    ∀ (j : Nat) (s : State) (ptr : BitVec 64) (cap off : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    j+r=hp → j<hp → VIo off0 cap (pathSig pk sk msg layer tree kp j).length off ptr →
    s.pc = 0x223460#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 29#5) = BitVec.zeroExtend 64 kp →
      s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j →
      s.readReg64 (.gpr 21#5) = tree →
      s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 layer →
      s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp →
      s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp j).length) →
      s.readReg64 (.gpr 26#5) = ptr →
    (∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (pathSig pk sk msg layer tree kp hp).length off1 ptr1 → t.pc = 0x2234e4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp hp).length) →
      t.readReg64 (.gpr 26#5) = ptr1 → KeepRegsV [20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 616#64) 32 ∗
       VMo (s.sp + 4904#64) off0 cap1 ptr1 off1 (pathSig pk sk msg layer tree kp hp) ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp hp).length)) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (Bank s.sp pk sk ∗
       memRegion (s.sp + 616#64) 32 ∗
       VMo (s.sp + 4904#64) off0 cap ptr off (pathSig pk sk msg layer tree kp j) ∗
       ((s.sp + 4920#64) ↦₆₄ BitVec.ofNat 64 ((pathSig pk sk msg layer tree kp j).length)) ∗ F) post := by
  induction r with
  | zero => intro j s ptr cap off F target post c hj;omega
  | succ r ih =>
    intro j s ptr cap off F target post c hj hv hpc hrun hal x29 x19 x21 x27 x20 x25 x26 next
    refine pathStep hms hmc s pk sk msg layer tree kp hsk hmsg hp j hh hj ptr off0 cap off hv hf
      F target post hpc hrun hal x29 x19 x21 x27 x20 x25 x26 ?_
    intro u cu p ou vi up ur ua us uj ul um ku
    by_cases done : j+1=hp
    · rw [ite_eq_left done] at up
      rw [done] at vi uj ul ⊢
      exact next u cu p ou vi up ur ua us uj ul um ku
    · rw [ite_eq_right done] at up
      refine Harness.Sha2.Sched.pre_eq ?_ (ih (j+1) u p cu ou F target post (by omega) (by omega)
        vi up ur ua ((ku.1 29#5 (by decide)).trans x29) uj ((ku.1 21#5 (by decide)).trans x21) ((ku.1 27#5 (by decide)).trans x27) ((ku.1 20#5 (by decide)).trans x20) ul um ?_)
      · rw [us]
      intro t cap1 ptr1 off1 v tp tr ta ts tj tl tm kt
      refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 v tp tr ta (ts.trans us) tj tl tm (ku.trans kt))
      rw [us]

end Harness.Sha2.Sign32
