import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Recover
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

set_option maxRecDepth 24000 in
set_option maxHeartbeats 44000000 in
theorem forsPhase (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (d : Info) (md : BitVec 64) (bytes : List (BitVec 8)) (a k lo : Nat)
    (g : Valid d 32) (loc : Local d s.sp) (ha : 0 < a) (hA : a ≤ 14) (hk0 : 2 ≤ k) (hk : k ≤ 35)
    (hbl : bytes.length < 2^32) (hL : (a*k+7)/8 ≤ bytes.length) (hf : lo+80000 ≤ 0x1000000) (leaf mask : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2236e0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = leaf)
    (x23 : s.readReg64 (.gpr 23#5) = mask)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 bytes.length)
    (x29 : s.readReg64 (.gpr 29#5) = md)
    (next : ∀ (t : State) (off0 cap : Nat) (ptr : BitVec 64) (off last : Nat),
      last ≤ lo+80000 → lo ≤ off0 → off0 ≤ lo+900 → VIo off0 cap (signedForest d bytes a k).length off ptr → t.pc = 0x223338#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (signedForest d bytes a k).length →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 29#5) = md →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 bytes.length →
      t.readReg64 (.gpr 19#5) = leaf →
      t.readReg64 (.gpr 23#5) = mask → (∀ r ∈ [20#5, 21#5], t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧ (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      SepWP Harness.Text.textProg target t
      ((s.sp ↦₆₄ (s.sp + 344#64)) ∗
       ((s.sp + 24#64) ↦₆₄ leaf) ∗
       ((s.sp + 32#64) ↦₆₄ mask) ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 76#64) 4 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 168#64) 4 ∗
       memRegion (s.sp + 172#64) 4 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 4 ∗
       memRegion (s.sp + 188#64) 4 ∗
       memRegion (s.sp + 192#64) 4 ∗
       memRegion (s.sp + 196#64) 4 ∗
       ((s.sp + 200#64) ↦₆₄ ptr) ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       ((s.sp + 344#64) ↦₆₄ d.tree) ∗
       ((s.sp + 352#64) ↦₃₂ 0#32) ∗
       ((s.sp + 356#64) ↦₃₂ 3#32) ∗
       ((s.sp + 360#64) ↦₃₂ d.kp) ∗
       ((s.sp + 528#64) ↦ₛ (forestPK d bytes a k)) ∗
       memRegion (s.sp + 616#64) 256 ∗
       memRegion (s.sp + 4936#64) 4 ∗
       Env d ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64) ∗
       Fifteens ∗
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
       memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 32#64) 8 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 76#64) 4 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 168#64) 4 ∗
       memRegion (s.sp + 172#64) 4 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 4 ∗
       memRegion (s.sp + 188#64) 4 ∗
       memRegion (s.sp + 192#64) 4 ∗
       memRegion (s.sp + 196#64) 4 ∗
       memRegion (s.sp + 200#64) 4 ∗
       memRegion (s.sp + 204#64) 4 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       ((s.sp + 344#64) ↦₆₄ d.tree) ∗
       ((s.sp + 352#64) ↦₃₂ 0#32) ∗
       ((s.sp + 356#64) ↦₃₂ 3#32) ∗
       ((s.sp + 360#64) ↦₃₂ d.kp) ∗
       memRegion (s.sp + 528#64) 8 ∗
       memRegion (s.sp + 536#64) 8 ∗
       memRegion (s.sp + 544#64) 8 ∗
       memRegion (s.sp + 552#64) 8 ∗
       ((s.sp + 616#64) ↦₆₄ 0#64) ∗
       ((s.sp + 624#64) ↦₆₄ 4#64) ∗
       ((s.sp + 632#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 640#64) 232 ∗
       memRegion (s.sp + 4936#64) 4 ∗
       Env d ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64) ∗
       Fifteens ∗
       Work s.sp ∗
       (md ↦ₛ bytes) ∗
       HeapAt lo ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (signForest hms hmc s d md bytes a k lo g loc ha hA (by omega) hk hbl hL (by omega)
    leaf mask (memRegion s.sp 8 ∗
       memRegion (s.sp + 204#64) 4 ∗
       ((s.sp + 344#64) ↦₆₄ d.tree) ∗
       ((s.sp + 352#64) ↦₃₂ 0#32) ∗
       ((s.sp + 356#64) ↦₃₂ 3#32) ∗
       ((s.sp + 360#64) ↦₃₂ d.kp) ∗
       memRegion (s.sp + 552#64) 8 ∗
       Fifteens ∗ F) target post hpc hrun hal x19 x23 x26 x27 x28 x29 ?_)
  · frame_perm
  intro u off0 cap ptr off low high v up ur ua us u22 u23 u26 u27 u28 u29 ku
  have len := length205 a k hA hk
  have oh : off+9500 ≤ 0x1000000 ∧ off+9000 ≤ lo+80000 := by
    have hc := v.2.2.2.1
    have ho := v.2.2.2.2.2.1
    rw [lenSigned] at hc;omega
  refine Harness.Sha2.Sched.pre_eq ?_ (recover hms hmc u d md ptr bytes a k off cap leaf mask
    (goodRequest u.sp d md ptr bytes a k g ha hA hk0 hk hbl hL) (by rw [us];exact loc) oh.1
    (memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 76#64) 4 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 168#64) 4 ∗
       memRegion (s.sp + 172#64) 4 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 4 ∗
       memRegion (s.sp + 188#64) 4 ∗
       memRegion (s.sp + 192#64) 4 ∗
       memRegion (s.sp + 196#64) 4 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 616#64) 256 ∗
       memRegion (s.sp + 4936#64) 4 ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64) ∗
       d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       memRegion (ptr + BitVec.ofNat 64 (signedForest d bytes a k).length) (cap - (signedForest d bytes a k).length) ∗
       memRegion (newPtr1 off0) (off-off0-cap) ∗
       memRegion (newPtr1 lo) (off0-lo) ∗ F) target post up ur ua u22 u23 u26 u27 u28 u29 ?_)
  · rw [us]
    rw [memRegion_split' (b := (s.sp + 200#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 204#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    simp only [VMo,Env,Vfy32.XEnv,BitVec.add_assoc,BitVec.reduceAdd]
    frame_perm
  intro t last lim tp tr ta ts t22 t27 t26 t29 t28 t19 t23 kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t off0 cap ptr off last (Nat.le_trans lim oh.2)
    low high v tp tr ta (ts.trans us) t22 t27 t26 t29 t28 t19 t23
    ⟨fun r h => (kt.1 r h).trans (ku.1 r (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢;first | exact h | simp [h])),
      (congrArg Prod.snd kt.2.2).trans ku.2⟩)
  rw [us]
  simp only [Env,Vfy32.XEnv];frame_perm

end Harness.Sha2.Sign32
