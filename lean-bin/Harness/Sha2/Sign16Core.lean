import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Reuse
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors16Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

set_option maxRecDepth 25000 in
set_option maxHeartbeats 42000000 in
/-- The actual FORS signature is used twice: to derive the message
at layer zero and as the middle slice of the returned signature. -/
theorem signCore (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (z : Info) (md : BitVec 64) (bytes : List (BitVec 8)) (a k lo : Nat)
    (g : Valid z 16) (loc : Local z s.sp) (ha : 0 < a) (hA : a ≤ 14) (hk0 : 2 ≤ k) (hk : k ≤ 35)
    (hbl : bytes.length < 2^32) (hL : (a*k+7)/8 ≤ bytes.length)
    (P out : BitVec 64) (T i hp d : Nat) (r : List (BitVec 8)) (hr : r.length = 16) (hT : T < 2^64) (hi : i < 2^hp) (hp0 : 0 < hp) (hh : hp ≤ 9) (hd0 : 0 < d) (hd : d ≤ 22)
    (bound : 16+16*(a+1)*k+d*(560+16*hp) < 65536)
    (hf : lo+2964000 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214ec8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 i)
    (x22 : s.readReg64 (.gpr 22#5) = out)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 bytes.length)
    (x28 : s.readReg64 (.gpr 28#5) = md)
    (x25 : s.readReg64 (.gpr 25#5) = P)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 T)
    (next : ∀ (t : State) (C pos : Nat) (J0 : SepProp),
      0 < (r ++ (signedForest z bytes a k) ++ (htBytes z.pk z.sk (forestPK z bytes a k) T i hp d)).length ∧ (r ++ (signedForest z bytes a k) ++ (htBytes z.pk z.sk (forestPK z bytes a k) T i hp d)).length < 65536 →
      (r ++ (signedForest z bytes a k) ++ (htBytes z.pk z.sk (forestPK z bytes a k) T i hp d)).length ≤ C → pos+C ≤ 0x1000000 →
      t.pc = 0x215020#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      SepWP Harness.Text.textProg target t
      ((out ↦₆₄ BitVec.ofNat 64 C) ∗
       ((out + 8#64) ↦₆₄ newPtr1 pos) ∗
       ((out + 16#64) ↦₆₄ BitVec.ofNat 64 ((r ++ (signedForest z bytes a k) ++ (htBytes z.pk z.sk (forestPK z bytes a k) T i hp d)).length)) ∗
       (newPtr1 pos ↦ₛ (r ++ (signedForest z bytes a k) ++ (htBytes z.pk z.sk (forestPK z bytes a k) T i hp d))) ∗
       J0 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 8 ∗
       memRegion (s.sp + 16#64) 8 ∗
       memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 32#64) 8 ∗
       memRegion (s.sp + 40#64) 8 ∗
       ((s.sp + 48#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 68#64) 4 ∗
       memRegion (s.sp + 72#64) 4 ∗
       memRegion (s.sp + 76#64) 4 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 4 ∗
       memRegion (s.sp + 100#64) 12 ∗
       memRegion (s.sp + 112#64) 4 ∗
       memRegion (s.sp + 116#64) 12 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 132#64) 12 ∗
       memRegion (s.sp + 144#64) 4 ∗
       memRegion (s.sp + 148#64) 12 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 164#64) 12 ∗
       memRegion (s.sp + 176#64) 4 ∗
       memRegion (s.sp + 180#64) 12 ∗
       memRegion (s.sp + 200#64) 4 ∗
       memRegion (s.sp + 204#64) 4 ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 220#64) 4 ∗
       memRegion (s.sp + 224#64) 4 ∗
       memRegion (s.sp + 228#64) 12 ∗
       memRegion (s.sp + 240#64) 4 ∗
       memRegion (s.sp + 244#64) 12 ∗
       memRegion (s.sp + 256#64) 4 ∗
       memRegion (s.sp + 260#64) 12 ∗
       memRegion (s.sp + 272#64) 4 ∗
       memRegion (s.sp + 276#64) 12 ∗
       ((s.sp + 352#64) ↦₆₄ z.tree) ∗
       ((s.sp + 360#64) ↦₃₂ 0#32) ∗
       ((s.sp + 364#64) ↦₃₂ 3#32) ∗
       ((s.sp + 368#64) ↦₃₂ z.kp) ∗
       memRegion (s.sp + 496#64) 24 ∗
       memRegion (s.sp + 520#64) 16 ∗
       memRegion (s.sp + 536#64) 8 ∗
       memRegion (s.sp + 544#64) 8 ∗
       memRegion (s.sp + 552#64) 8 ∗
       ((s.sp + 560#64) ↦₆₄ z.tree) ∗
       ((s.sp + 568#64) ↦₃₂ 0#32) ∗
       ((s.sp + 572#64) ↦₃₂ 3#32) ∗
       ((s.sp + 576#64) ↦₃₂ z.kp) ∗
       memRegion (s.sp + 580#64) 4268 ∗
       ((s.sp + 4848#64) ↦₆₄ 0#64) ∗
       ((s.sp + 4856#64) ↦₆₄ 4#64) ∗
       ((s.sp + 4864#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 4872#64) 232 ∗
       memRegion (s.sp + 5104#64) 4032 ∗
       memRegion (s.sp + 9144#64) 8 ∗
       ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 d) ∗
       BitLanes ∗
       ((s.sp + 312#64) ↦ₛ r) ∗
       memRegion out 24 ∗
       (md ↦ₛ bytes) ∗
       ((s.sp + 296#64) ↦ₛ z.sk) ∗
       ((s.sp + 448#64) ↦ₛ enc32 (seedSt z.pk)) ∗
       RoX ∗
       Work s.sp ∗
       HeapAt lo ∗ F) post := by
  obtain ⟨spk,seed,ap⟩ := loc
  refine Harness.Sha2.Sched.pre_eq ?_ (forsPhase hms hmc s z md bytes a k lo g ⟨spk,seed,ap⟩
    ha hA hk0 hk hbl hL (by omega) (BitVec.ofNat 64 i) (out) (P) (BitVec.ofNat 64 hp)
    (((s.sp + 48#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       memRegion (s.sp + 76#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 100#64) 12 ∗
       memRegion (s.sp + 116#64) 12 ∗
       memRegion (s.sp + 132#64) 12 ∗
       memRegion (s.sp + 148#64) 12 ∗
       memRegion (s.sp + 164#64) 12 ∗
       memRegion (s.sp + 180#64) 12 ∗
       memRegion (s.sp + 204#64) 4 ∗
       memRegion (s.sp + 220#64) 4 ∗
       memRegion (s.sp + 228#64) 12 ∗
       memRegion (s.sp + 244#64) 12 ∗
       memRegion (s.sp + 260#64) 12 ∗
       memRegion (s.sp + 276#64) 12 ∗
       memRegion (s.sp + 496#64) 24 ∗
       memRegion (s.sp + 580#64) 4268 ∗
       memRegion (s.sp + 5104#64) 4032 ∗
       ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 d) ∗
       BitLanes ∗
       ((s.sp + 312#64) ↦ₛ r) ∗
       memRegion out 24 ∗
       Zeros ∗
       Ones ∗ F) target post hpc hrun hal x19 x22 x27 x26 x29 x28 x25 ?_)
  · simp only [Env,RoX,RoW,Info.A,ap,spk,seed,BitVec.add_assoc,BitVec.reduceAdd]
    frame_perm
  intro u off0 cap ptr off last high _ _ _ up ur ua us u24 u23 u26 u27 u28 u29 u19 u20 u22 u25 ku
  have fl : 16 ≤ (signedForest z bytes a k).length := by
    rw [lenSigned]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < a+1))
      (Nat.le_mul_of_pos_right _ (by omega))
  refine SepWP.weaken_pre ?_ (signTail hms hmc u P out ptr z.pk z.sk (forestPK z bytes a k) r (signedForest z bytes a k) T i hp d
    hT hi hp0 hh hd0 hd g.pk g.sk (pubLength ..) hr fl (by rw [lenSigned];exact bound)
    last (by omega) (memRegion (s.sp + 4#64) 4 ∗
       memRegion (s.sp + 16#64) 24 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 68#64) 4 ∗
       memRegion (s.sp + 352#64) 20 ∗
       memRegion (s.sp + 9148#64) 4 ∗
       (md ↦ₛ bytes) ∗
       memRegion (ptr + BitVec.ofNat 64 (signedForest z bytes a k).length) (cap - (signedForest z bytes a k).length) ∗
       memRegion (newPtr1 off0) (off-off0-cap) ∗
       memRegion (newPtr1 lo) (off0-lo) ∗
       memRegion (newPtr1 off) (last-off) ∗ F) target post up ur ua
    ((ku.1 21#5 (by decide)).trans x21) u20 u23 u19 u22 u24 u25 ?_)
  · rw [us]
    simp only [Env,RoX,RoW,Info.A,ap,spk,seed,BitVec.add_assoc,BitVec.reduceAdd]
    refine Mgf.ent1 (by sep_focus) (recycle s.sp P out ptr z bytes a k cap i hp) ?_
    exact Entails.of_eq (by frame_perm)
  intro t C pos J0 hsz hc hf' tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t C pos (J0 ∗ memRegion (s.sp + 4#64) 4 ∗
       memRegion (s.sp + 16#64) 24 ∗
       memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 68#64) 4 ∗
       memRegion (s.sp + 352#64) 20 ∗
       memRegion (s.sp + 9148#64) 4 ∗
       (md ↦ₛ bytes) ∗
       memRegion (ptr + BitVec.ofNat 64 (signedForest z bytes a k).length) (cap - (signedForest z bytes a k).length) ∗
       memRegion (newPtr1 off0) (off-off0-cap) ∗
       memRegion (newPtr1 lo) (off0-lo) ∗
       memRegion (newPtr1 off) (last-off)) hsz hc hf' tp tr ta
    (ts.trans us) ((congrArg Prod.snd ct).trans ku.2))
  frame_perm

end Harness.Sha2.Sign16
