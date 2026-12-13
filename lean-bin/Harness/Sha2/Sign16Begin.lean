import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Turn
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

def Cached (sp : BitVec 64) (d : Info) (dp : BitVec 64) (_a : Nat) (k : Nat)  : SepProp :=
    ((sp + 56#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       ((sp + 68#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((sp + 72#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((sp + 88#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((sp + 96#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((sp + 112#64) ↦₃₂ ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ 128#8 ++ 0#8)) ∗
       ((sp + 128#64) ↦₃₂ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))) ∗
       ((sp + 144#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((sp + 160#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((sp + 176#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((sp + 200#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((sp + 216#64) ↦₃₂ (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8)))) ∗
       ((sp + 224#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((sp + 240#64) ↦₃₂ (iv d).2.2.1) ∗
       ((sp + 256#64) ↦₃₂ (iv d).2.1) ∗
       ((sp + 272#64) ↦₃₂ (iv d).1) ∗
       ((sp + 9144#64) ↦₆₄ dp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem clearLanes (s : State) (d : Info) (dp : BitVec 64) (i dig a : Nat) (k : Nat)  (data : List (BitVec 8))
    (off0 cap1 off1 : Nat) (ptr1 : BitVec 64) :
    VMo (s.sp + 536#64) off0 cap1 ptr1 off1 (data ++ FBatch16.secret d (dig+i*2^a)) ∗
       ((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 (data.length+16)) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       Work s.sp ∗
       Env d ∗
       memRegion (s.sp + 4848#64) 256 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       ((s.sp + 68#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 72#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 88#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 96#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 112#64) ↦₃₂ ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))) ∗
       ((s.sp + 144#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 176#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 200#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 216#64) ↦₃₂ (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8)))) ∗
       ((s.sp + 224#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 240#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 256#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 272#64) ↦₃₂ (iv d).1) ∗
       ((s.sp + 9144#64) ↦₆₄ dp) ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ⊢ VMo (s.sp + 536#64) off0 cap1 ptr1 off1 (data ++ FBatch16.secret d (dig+i*2^a)) ∗
       ((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 ((data ++ FBatch16.secret d (dig+i*2^a)).length)) ∗
       Work s.sp ∗
       Env d ∗
       memRegion (s.sp + 4848#64) 16 ∗
       memRegion (s.sp + 4864#64) 240 ∗
       Cached s.sp d dp a k ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 data.length) := by
  rw [List.length_append,FBatch16.secret_len,Cached,memRegion_split' (b := (s.sp + 4848#64)) (N := 256) (n := 16) (k := 240)
      (b' := (s.sp + 4864#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]

  exact Entails.of_eq (by frame_perm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem beginTree (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (hf : off0 + 4*(data.length+16) ≤ 0x1000000)
    (d : Info) (dp : BitVec 64) (i dig a : Nat) (g : Valid d 16) (hA : a ≤ 14) (hD : dig < 2^a) (f : Fits i a) (k : Nat)  (ha : 0 < a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21516c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 4848#64))
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 i)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (x24 : s.readReg64 (.gpr 24#5) = ptr) (vec8 : BitVec.truncate 64 (s.readVReg128 8#5) = (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8))))
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (data ++ FBatch16.secret d (dig+i*2^a)).length off1 ptr1 → t.pc = 0x2153d4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 i →
      t.readReg64 (.gpr 29#5) = BitVec.ofNat 64 dig →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 0 →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (a-0) →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 ((data ++ FBatch16.secret d (dig+i*2^a)).length) →
      t.readReg64 (.gpr 24#5) = ptr1 →
      t.readReg64 (.gpr 19#5) = (s.sp + 4848#64) → KeepRegsV [21#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 536#64) off0 cap1 ptr1 off1 (data ++ FBatch16.secret d (dig+i*2^a)) ∗
       ((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 ((data ++ FBatch16.secret d (dig+i*2^a)).length)) ∗
       Work s.sp ∗
       Env d ∗
       memRegion (s.sp + 4848#64) 16 ∗
       memRegion (s.sp + 4864#64) 240 ∗
       Cached s.sp d dp a k ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 536#64) off0 cap ptr off data ∗
       ((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       Work s.sp ∗
       Env d ∗
       memRegion (s.sp + 4848#64) 256 ∗
       Cached s.sp d dp a k ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗ F) post := by
  rw [splitWork s.sp 112 (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (emitSecret hms hmc s ptr off0 cap off data hv hf d dp i dig a g hA hD f
    (((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       Kg16.PairLen ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 112) (20480 - 112) ∗ F) target post hpc hrun hal x19 x22 x26 x24 vec8 ?_)
  · simp only [Env,Cached];frame_perm
  intro u cap1 ptr1 off1 hv1 up ur ua us u20 u24 u22 u26 u29 u19 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (beginPath u i dig a k ha hA hD
    (memRegion (s.sp + 4848#64) 256 ∗
       VMo (s.sp + 536#64) off0 cap1 ptr1 off1 (data ++ FBatch16.secret d (dig+i*2^a)) ∗
       ((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 (data.length+16)) ∗
       ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 112#64) ↦₃₂ ((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8))) ∗
       ((s.sp + 144#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 176#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 200#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 68#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 72#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 88#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 96#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 224#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 240#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 256#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 272#64) ↦₃₂ (iv d).1) ∗
       KTab ∗
       ((s.sp + 9144#64) ↦₆₄ dp) ∗
       ((s.sp + 216#64) ↦₃₂ (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8)))) ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗
       d.A ∗
       (d.skp ↦ₛ d.sk) ∗
       ((d.seed + 64#64) ↦ₛ enc32 (seedSt d.pk)) ∗
       Tables ∗
       Kg16.PairLen ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 112) (20480 - 112) ∗ F) target post up ur ua u22 u26 u29 ?_)
  · rw [us];frame_perm
  intro v vp vr va vs v22 v29 v23 v25 v26 kv
  refine SepWP.weaken_pre ?_ (next v cap1 ptr1 off1 (by rw [List.length_append,FBatch16.secret_len];exact hv1)
    vp vr va (vs.trans us) v22 v29 v23 v25 v26 (by rw [List.length_append,FBatch16.secret_len];exact ((kv.1 20#5 (by decide)).trans u20)) ((kv.1 24#5 (by decide)).trans u24) ((kv.1 19#5 (by decide)).trans u19)
    (ku.trans (KeepRegsV.mono (by decide) kv)))
  rw [us]
  refine Mgf.ent1 (F := F) ?_ (clearLanes s d dp i dig a k data off0 cap1 off1 ptr1) ?_
  · rw [splitWork s.sp 112 (by decide),Env];frame_perm
  · exact Entails.of_eq (by simp only [sepConj_assoc])

end Harness.Sha2.Sign16
