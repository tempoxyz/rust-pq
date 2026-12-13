import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Zero
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors24Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude

set_option maxRecDepth 28000 in
set_option maxHeartbeats 26000000 in
theorem emitSecret (hms : MemsetOk) (hmc : MemcpyOk)
    (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (hf : off0 + 4*(data.length+24) ≤ 0x1000000)
    (d : Info) (dp : BitVec 64) (i dig a : Nat) (g : Valid d 24) (hA : a ≤ 14) (hD : dig < 2^a) (f : Fits i a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21cdd0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x18 : s.readReg64 (.gpr 18#5) = (s.sp + 4976#64))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 i)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 data.length)
    (x20 : s.readReg64 (.gpr 20#5) = ptr) (_vec8 : True)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (data.length+24) off1 ptr1 → t.pc = 0x21d0b4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (data.length+24) →
      t.readReg64 (.gpr 20#5) = ptr1 →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 dig → KeepRegsV [21#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 664#64) off0 cap1 ptr1 off1 (data ++ FBatch24.secret d (dig+i*2^a)) ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 (data.length+24)) ∗
       ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 60#64) ↦₃₂ ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 64#64) ↦₆₄ (0x0#32 ++ 0x0#32)) ∗
       ((s.sp + 72#64) ↦₆₄ (0x370#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 120#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 144#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       ((s.sp + 84#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 88#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 256#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 268#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 272#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 288#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 304#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 320#64) ↦₃₂ (iv d).1) ∗
       KTab ∗
       memRegion (s.sp + 4976#64) 256 ∗
       ((s.sp + 240#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((s.sp + 224#64) ↦₆₄ dp) ∗
       ((s.sp + 176#64) ↦₃₂ (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8)))) ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 224#64) ↦₆₄ dp) ∗
       ((s.sp + 176#64) ↦₃₂ (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8)))) ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 4976#64) 256 ∗
       VMo (s.sp + 664#64) off0 cap ptr off data ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 60#64) ↦₃₂ ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 64#64) ↦₆₄ (0x0#32 ++ 0x0#32)) ∗
       ((s.sp + 72#64) ↦₆₄ (0x370#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 120#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 144#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       ((s.sp + 84#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 88#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 256#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 268#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 272#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 288#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 304#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 320#64) ↦₃₂ (iv d).1) ∗
       KTab ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (zeroTail hms s d dp i dig a data.length hA hD f
    (VMo (s.sp + 664#64) off0 cap ptr off data ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 60#64) ↦₃₂ ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 64#64) ↦₆₄ (0x0#32 ++ 0x0#32)) ∗
       ((s.sp + 72#64) ↦₆₄ (0x370#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 120#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 144#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       ((s.sp + 84#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 88#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 256#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 268#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 272#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 288#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 304#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 320#64) ↦₃₂ (iv d).1) ∗
       KTab ∗ F) target post hpc hrun hal x18 x25 x26 x23 ?_)
  · simp only [sepConj_assoc]
  intro u up ur ua us u19 u22 u26 u24 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (derive u d (dig+i*2^a) g
    (VMo (s.sp + 664#64) off0 cap ptr off data ∗
       ((s.sp + 128#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       stackFrameAt s.sp 112 ∗
       ((s.sp + 240#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((s.sp + 224#64) ↦₆₄ dp) ∗
       ((s.sp + 176#64) ↦₃₂ (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8)))) ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗ F) target post up ur ua u19 u22  trivial ?_)
  · rw [us];frame_perm
  intro v r vp vr va vs secret v23 v29 v27 v25 v22 v19 kv
  refine Harness.Sha2.Sched.pre_eq ?_ (appendSecret hmc v ptr off0 cap off data hv hf (iv d) r
    (FBatch24.secret d (dig+i*2^a)) secret
    (((s.sp + 84#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 88#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       memRegion (s.sp + 4976#64) 256 ∗
       ((s.sp + 60#64) ↦₃₂ ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 64#64) ↦₆₄ (0x0#32 ++ 0x0#32)) ∗
       ((s.sp + 72#64) ↦₆₄ (0x370#32 ++ 0x0#32)) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 120#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 144#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       KTab ∗
       ((s.sp + 240#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((s.sp + 224#64) ↦₆₄ dp) ∗
       ((s.sp + 176#64) ↦₃₂ (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8)))) ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗ F) target post vp vr va (((kv.1 20#5 (by decide)).trans (ku.1 20#5 (by decide))).trans x20) v23 v29 v27 v25 v22 v19 ?_)
  · rw [vs,us];frame_perm
  intro t cap1 ptr1 off1 hv1 tp tr ta ts t23 t20 kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 hv1 tp tr ta (ts.trans (vs.trans us))
    t23 t20 (((kt.1 26#5 (by decide)).trans (kv.1 26#5 (by decide))).trans u26) (((kt.1 24#5 (by decide)).trans (kv.1 24#5 (by decide))).trans u24)
    (((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kv)).trans
      (KeepRegsV.mono (by decide) kt)))
  rw [vs,us];frame_perm

end Harness.Sha2.Sign24
