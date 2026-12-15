import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Reuse
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors24Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude

set_option maxRecDepth 25000 in
set_option maxHeartbeats 42000000 in
/-- The actual FORS signature is used twice: to derive the message
at layer zero and as the middle slice of the returned signature. -/
theorem signCore (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (z : Info) (md : BitVec 64) (bytes : List (BitVec 8)) (a k lo : Nat)
    (g : Valid z 24) (loc : Local z s.sp) (ha : 0 < a) (hA : a ≤ 14) (hk0 : 2 ≤ k) (hk : k ≤ 35)
    (hbl : bytes.length < 2^32) (hL : (a*k+7)/8 ≤ bytes.length)
    (P out : BitVec 64) (T i hp d : Nat) (r : List (BitVec 8)) (hr : r.length = 24) (hT : T < 2^64) (hi : i < 2^hp) (hp0 : 0 < hp) (hh : hp ≤ 9) (hd0 : 0 < d) (hd : d ≤ 22)
    (bound : 24+24*(a+1)*k+d*(1224+24*hp) < 65536)
    (hf : lo+2964000 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21caf4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x23 : s.readReg64 (.gpr 23#5) = out)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 bytes.length)
    (x28 : s.readReg64 (.gpr 28#5) = md)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 T)
    (next : ∀ (t : State) (C pos : Nat) (J0 : SepProp),
      0 < (r ++ (signedForest z bytes a k) ++ (htBytes z.pk z.sk (forestPK z bytes a k) T i hp d)).length ∧ (r ++ (signedForest z bytes a k) ++ (htBytes z.pk z.sk (forestPK z bytes a k) T i hp d)).length < 65536 →
      (r ++ (signedForest z bytes a k) ++ (htBytes z.pk z.sk (forestPK z bytes a k) T i hp d)).length ≤ C → pos+C ≤ 0x1000000 →
      t.pc = 0x21cc4c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((out ↦₆₄ BitVec.ofNat 64 C) ∗
       ((out + 8#64) ↦₆₄ newPtr1 pos) ∗
       ((out + 16#64) ↦₆₄ BitVec.ofNat 64 ((r ++ (signedForest z bytes a k) ++ (htBytes z.pk z.sk (forestPK z bytes a k) T i hp d)).length)) ∗
       (newPtr1 pos ↦ₛ (r ++ (signedForest z bytes a k) ++ (htBytes z.pk z.sk (forestPK z bytes a k) T i hp d))) ∗
       J0 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 8 ∗
       memRegion (s.sp + 24#64) 8 ∗
       ((s.sp + 32#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((s.sp + 48#64) ↦₆₄ P) ∗
       memRegion (s.sp + 60#64) 4 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 84#64) 4 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 120#64) 4 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 144#64) 4 ∗
       memRegion (s.sp + 148#64) 12 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 164#64) 12 ∗
       memRegion (s.sp + 176#64) 4 ∗
       memRegion (s.sp + 180#64) 12 ∗
       memRegion (s.sp + 192#64) 8 ∗
       memRegion (s.sp + 200#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       ((s.sp + 248#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       memRegion (s.sp + 256#64) 4 ∗
       memRegion (s.sp + 260#64) 4 ∗
       memRegion (s.sp + 268#64) 4 ∗
       memRegion (s.sp + 272#64) 4 ∗
       memRegion (s.sp + 276#64) 12 ∗
       memRegion (s.sp + 288#64) 4 ∗
       memRegion (s.sp + 292#64) 12 ∗
       memRegion (s.sp + 304#64) 4 ∗
       memRegion (s.sp + 308#64) 12 ∗
       memRegion (s.sp + 320#64) 4 ∗
       memRegion (s.sp + 324#64) 12 ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       memRegion (s.sp + 368#64) 8 ∗
       memRegion (s.sp + 376#64) 8 ∗
       ((s.sp + 464#64) ↦₆₄ z.tree) ∗
       ((s.sp + 472#64) ↦₃₂ 0#32) ∗
       ((s.sp + 476#64) ↦₃₂ 3#32) ∗
       ((s.sp + 480#64) ↦₃₂ z.kp) ∗
       memRegion (s.sp + 616#64) 24 ∗
       memRegion (s.sp + 640#64) 24 ∗
       memRegion (s.sp + 664#64) 8 ∗
       memRegion (s.sp + 672#64) 8 ∗
       memRegion (s.sp + 680#64) 8 ∗
       ((s.sp + 688#64) ↦₆₄ z.tree) ∗
       ((s.sp + 696#64) ↦₃₂ 0#32) ∗
       ((s.sp + 700#64) ↦₃₂ 3#32) ∗
       ((s.sp + 704#64) ↦₃₂ z.kp) ∗
       memRegion (s.sp + 708#64) 4268 ∗
       ((s.sp + 4976#64) ↦₆₄ 0#64) ∗
       ((s.sp + 4984#64) ↦₆₄ 4#64) ∗
       ((s.sp + 4992#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 5000#64) 232 ∗
       memRegion (s.sp + 5232#64) 4032 ∗
       ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 d) ∗
       BitLanes ∗
       ((s.sp + 416#64) ↦ₛ r) ∗
       memRegion out 24 ∗
       (0x200210#64 ↦₆₄ᵣ 0#64) ∗ (0x200218#64 ↦₆₄ᵣ 0x37000000000#64) ∗
       (md ↦ₛ bytes) ∗
       ((s.sp + 392#64) ↦ₛ z.sk) ∗
       ((s.sp + 560#64) ↦ₛ enc32 (seedSt z.pk)) ∗
       ((s.sp + 496#64) ↦ₛ C512.enc64 (seedSt512 z.pk)) ∗
       RoX ∗
       Work s.sp ∗
       HeapAt lo ∗ F) post := by
  obtain ⟨spk,seed,ap⟩ := loc
  refine Harness.Sha2.Sched.pre_eq ?_ (forsPhase hms hmc s z md bytes a k lo g ⟨spk,seed,ap⟩
    ha hA hk0 hk hbl hL (by omega) (out) (BitVec.ofNat 64 hp)
    (((s.sp + 32#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((s.sp + 48#64) ↦₆₄ P) ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 148#64) 12 ∗
       memRegion (s.sp + 164#64) 12 ∗
       memRegion (s.sp + 180#64) 12 ∗
       memRegion (s.sp + 200#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 260#64) 4 ∗
       memRegion (s.sp + 276#64) 12 ∗
       memRegion (s.sp + 292#64) 12 ∗
       memRegion (s.sp + 308#64) 12 ∗
       memRegion (s.sp + 324#64) 12 ∗
       memRegion (s.sp + 616#64) 24 ∗
       memRegion (s.sp + 708#64) 4268 ∗
       memRegion (s.sp + 5232#64) 4032 ∗
       ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 d) ∗
       BitLanes ∗
       ((s.sp + 416#64) ↦ₛ r) ∗
       memRegion out 24 ∗
       Zeros ∗
       Ones ∗ F) target post hpc hrun hal x23 x27 x26 x29 x28 ?_)
  · simp only [Env,RoX,RoW,Info.A,ap,spk,seed,BitVec.add_assoc,BitVec.reduceAdd]
    frame_perm
  intro u off0 cap ptr off last high _ _ _ up ur ua us u25 u24 u26 u27 u28 u29 u20 u23 ku
  have fl : 24 ≤ (signedForest z bytes a k).length := by
    rw [lenSigned]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < a+1))
      (Nat.le_mul_of_pos_right _ (by omega))
  refine SepWP.weaken_pre ?_ (signTail hms hmc u P out ptr z.pk z.sk (forestPK z bytes a k) r (signedForest z bytes a k) T i hp d
    hT hi hp0 hh hd0 hd g.pk g.sk (pubLength ..) hr fl (by rw [lenSigned];exact bound)
    last (by omega) (memRegion (s.sp + 4#64) 4 ∗
       memRegion (s.sp + 60#64) 20 ∗
       memRegion (s.sp + 84#64) 28 ∗
       memRegion (s.sp + 336#64) 48 ∗
       memRegion (s.sp + 464#64) 20 ∗
       (md ↦ₛ bytes) ∗
       (0x200210#64 ↦₆₄ᵣ 0#64) ∗ (0x200218#64 ↦₆₄ᵣ 0x37000000000#64) ∗
       memRegion (ptr + BitVec.ofNat 64 (signedForest z bytes a k).length) (cap - (signedForest z bytes a k).length) ∗
       memRegion (newPtr1 off0) (off-off0-cap) ∗
       memRegion (newPtr1 lo) (off0-lo) ∗
       memRegion (newPtr1 off) (last-off) ∗ F) target post up ur ua
    ((ku.1 21#5 (by decide)).trans x21) u20 u24 u25 u23 ?_)
  · rw [us]
    simp only [Env,RoX,RoW,Info.A,ap,spk,seed,BitVec.add_assoc,BitVec.reduceAdd]
    refine Mgf.ent1 (by sep_focus) (recycle s.sp P out ptr z bytes a k cap i hp) ?_
    exact Entails.of_eq (by frame_perm)
  intro t C pos J0 hsz hc hf' tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t C pos (J0 ∗ memRegion (s.sp + 4#64) 4 ∗
       memRegion (s.sp + 60#64) 20 ∗
       memRegion (s.sp + 84#64) 28 ∗
       memRegion (s.sp + 336#64) 48 ∗
       memRegion (s.sp + 464#64) 20 ∗
       (md ↦ₛ bytes) ∗
       (0x200210#64 ↦₆₄ᵣ 0#64) ∗ (0x200218#64 ↦₆₄ᵣ 0x37000000000#64) ∗
       memRegion (ptr + BitVec.ofNat 64 (signedForest z bytes a k).length) (cap - (signedForest z bytes a k).length) ∗
       memRegion (newPtr1 off0) (off-off0-cap) ∗
       memRegion (newPtr1 lo) (off0-lo) ∗
       memRegion (newPtr1 off) (last-off)) hsz hc hf' tp tr ta
    (ts.trans us) (ct.trans ku.2))
  frame_perm

end Harness.Sha2.Sign24
