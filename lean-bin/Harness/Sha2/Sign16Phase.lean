import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Recover
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors16Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

set_option maxRecDepth 24000 in
set_option maxHeartbeats 44000000 in
theorem forsPhase (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (d : Info) (md : BitVec 64) (bytes : List (BitVec 8)) (a k lo : Nat)
    (g : Valid d 16) (loc : Local d s.sp) (ha : 0 < a) (hA : a ≤ 14) (hk0 : 2 ≤ k) (hk : k ≤ 35)
    (hbl : bytes.length < 2^32) (hL : (a*k+7)/8 ≤ bytes.length) (hf : lo+80000 ≤ 0x1000000) (leaf mask par height : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214ec8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = leaf)
    (x22 : s.readReg64 (.gpr 22#5) = mask)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 bytes.length)
    (x28 : s.readReg64 (.gpr 28#5) = md)
    (x25 : s.readReg64 (.gpr 25#5) = par)
    (next : ∀ (t : State) (off0 cap : Nat) (ptr : BitVec 64) (off last : Nat),
      last ≤ lo+80000 → lo ≤ off0 → off0 ≤ lo+900 → VIo off0 cap (signedForest d bytes a k).length off ptr → t.pc = 0x214540#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 24#5) = ptr →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (signedForest d bytes a k).length →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 28#5) = md →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 bytes.length →
      t.readReg64 (.gpr 19#5) = leaf →
      t.readReg64 (.gpr 20#5) = height →
      t.readReg64 (.gpr 22#5) = mask →
      t.readReg64 (.gpr 25#5) = par → (∀ r ∈ [21#5], t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧ (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      SepWP Harness.Text.textProg target t
      ((s.sp ↦₆₄ (s.sp + 352#64)) ∗
       ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
       ((s.sp + 24#64) ↦₆₄ par) ∗
       ((s.sp + 32#64) ↦₆₄ leaf) ∗
       ((s.sp + 40#64) ↦₆₄ mask) ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 68#64) 4 ∗
       memRegion (s.sp + 72#64) 4 ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 (signedForest d bytes a k).length) ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 96#64) 4 ∗
       memRegion (s.sp + 112#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 144#64) 4 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 176#64) 4 ∗
       memRegion (s.sp + 200#64) 4 ∗
       ((s.sp + 208#64) ↦₆₄ height) ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 224#64) 4 ∗
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 256#64) 4 ∗
       memRegion (s.sp + 272#64) 4 ∗
       ((s.sp + 352#64) ↦₆₄ d.tree) ∗
       ((s.sp + 360#64) ↦₃₂ 0#32) ∗
       ((s.sp + 364#64) ↦₃₂ 3#32) ∗
       ((s.sp + 368#64) ↦₃₂ d.kp) ∗
       ((s.sp + 520#64) ↦ₛ (forestPK d bytes a k)) ∗
       ((s.sp + 536#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       ((s.sp + 544#64) ↦₆₄ ptr) ∗
       ((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 ((signedForest d bytes a k).length)) ∗
       memRegion (s.sp + 4848#64) 256 ∗
       memRegion (s.sp + 9144#64) 8 ∗
       Env d ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       TreeTyp ∗
       Work s.sp ∗
       (md ↦ₛ bytes) ∗
       (ptr ↦ₛ (signedForest d bytes a k)) ∗
       memRegion (ptr + BitVec.ofNat 64 (signedForest d bytes a k).length) (cap - (signedForest d bytes a k).length) ∗
       memRegion (newPtr1 off0) (off-off0-cap) ∗
       memRegion (newPtr1 lo) (off0-lo) ∗
       HeapAt last ∗
       memRegion (newPtr1 off) (last-off) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 8 ∗
       memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 32#64) 8 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 68#64) 4 ∗
       memRegion (s.sp + 72#64) 4 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 96#64) 4 ∗
       memRegion (s.sp + 112#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 144#64) 4 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 176#64) 4 ∗
       memRegion (s.sp + 200#64) 4 ∗
       ((s.sp + 208#64) ↦₆₄ height) ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 224#64) 4 ∗
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 256#64) 4 ∗
       memRegion (s.sp + 272#64) 4 ∗
       ((s.sp + 352#64) ↦₆₄ d.tree) ∗
       ((s.sp + 360#64) ↦₃₂ 0#32) ∗
       ((s.sp + 364#64) ↦₃₂ 3#32) ∗
       ((s.sp + 368#64) ↦₃₂ d.kp) ∗
       memRegion (s.sp + 520#64) 16 ∗
       memRegion (s.sp + 536#64) 8 ∗
       memRegion (s.sp + 544#64) 8 ∗
       memRegion (s.sp + 552#64) 8 ∗
       ((s.sp + 4848#64) ↦₆₄ 0#64) ∗
       ((s.sp + 4856#64) ↦₆₄ 4#64) ∗
       ((s.sp + 4864#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 4872#64) 232 ∗
       memRegion (s.sp + 9144#64) 8 ∗
       Env d ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       TreeTyp ∗
       Work s.sp ∗
       (md ↦ₛ bytes) ∗
       HeapAt lo ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (signForest hms hmc s d md bytes a k lo g loc ha hA (by omega) hk hbl hL (by omega)
    leaf mask par (memRegion s.sp 8 ∗
       ((s.sp + 208#64) ↦₆₄ height) ∗
       ((s.sp + 352#64) ↦₆₄ d.tree) ∗
       ((s.sp + 360#64) ↦₃₂ 0#32) ∗
       ((s.sp + 364#64) ↦₃₂ 3#32) ∗
       ((s.sp + 368#64) ↦₃₂ d.kp) ∗
       memRegion (s.sp + 520#64) 16 ∗
       ThashVals16.Tab2 ∗
       Fifteens ∗
       TreeTyp ∗ F) target post hpc hrun hal x19 x22 x27 x26 x29 x28 x25 ?_)
  · frame_perm
  intro u off0 cap ptr off low high v up ur ua us u20 u24 u26 u27 u28 ku
  have len := length205 a k hA hk
  have oh : off+9500 ≤ 0x1000000 ∧ off+9000 ≤ lo+80000 := by
    have hc := v.2.2.2.1
    have ho := v.2.2.2.2.2.1
    rw [lenSigned] at hc;omega
  refine Harness.Sha2.Sched.pre_eq ?_ (recover hms hmc u d md ptr bytes a k off cap leaf mask par height
    (goodRequest u.sp d md ptr bytes a k g ha hA hk0 hk hbl hL) (by rw [us];exact loc) oh.1
    (memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 68#64) 4 ∗
       memRegion (s.sp + 72#64) 4 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 96#64) 4 ∗
       memRegion (s.sp + 112#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 144#64) 4 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 176#64) 4 ∗
       memRegion (s.sp + 200#64) 4 ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 224#64) 4 ∗
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 256#64) 4 ∗
       memRegion (s.sp + 272#64) 4 ∗
       memRegion (s.sp + 4848#64) 256 ∗
       memRegion (s.sp + 9144#64) 8 ∗
       d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       memRegion (ptr + BitVec.ofNat 64 (signedForest d bytes a k).length) (cap - (signedForest d bytes a k).length) ∗
       memRegion (newPtr1 off0) (off-off0-cap) ∗
       memRegion (newPtr1 lo) (off0-lo) ∗ F) target post up ur ua u20 u24 u26 u27 u28 ?_)
  · rw [us]

    simp only [VMo,Env,Vfy16.XEnv,BitVec.add_assoc,BitVec.reduceAdd]
    frame_perm
  intro t last lim tp tr ta ts t24 t23 t26 t27 t28 t29 t19 t20 t22 t25 kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t off0 cap ptr off last (Nat.le_trans lim oh.2)
    low high v tp tr ta (ts.trans us) t24 t23 t26 t27 t28 t29 t19 t20 t22 t25
    ⟨fun r h => (kt.1 r h).trans (ku.1 r (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢;first | exact h | simp [h])),
      (congrArg Prod.snd kt.2.2).trans ku.2⟩)
  rw [us]
  simp only [Env,Vfy16.XEnv];frame_perm

end Harness.Sha2.Sign16
