import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Derive
import Harness.Sha2.Sign32Index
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem zeroTail (hms : MemsetOk) (s : State) (d : Info) (dp : BitVec 64) (i dig a : Nat) (len : Nat)
    (hA : a ≤ 14) (hD : dig < 2^a) (f : Fits i a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2239d4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x17 : s.readReg64 (.gpr 17#5) = (s.sp + 616#64))
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 i)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len)
    (next : ∀ t : State, t.pc = 0x223a14#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (dig+i*2^a) →
      t.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (be32 ((BitVec.ofNat 32 (dig+i*2^a)).extractLsb' 8 8 ++ (BitVec.ofNat 32 (dig+i*2^a)).extractLsb' 0 8 ++ (d.sk.getD 0 0#8) ++ (d.sk.getD 1 0#8))) → KeepRegsV [23#5, 20#5, 21#5, 25#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 160#64) ↦₆₄ dp) ∗
       ((s.sp + 140#64) ↦₃₂ (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8)))) ∗
       ((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗
       ((s.sp + 172#64) ↦₃₂ BitVec.ofNat 32 dig) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 len) ∗
       memRegion (s.sp + 616#64) 64 ∗
       ((s.sp + 680#64) ↦ₛ List.replicate 192 0#8) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 160#64) ↦₆₄ dp) ∗
       ((s.sp + 140#64) ↦₃₂ (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8)))) ∗
       ((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗
       memRegion (s.sp + 172#64) 4 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 616#64) 256 ∗ F) post := by
  refine selectIndex s d dp i dig a len hA hD f _ target post hpc hrun hal x17 x24 x22 ?_
  intro u up ur ua us u0 u1 u2 u30 u19 u22 ku
  rw [memRegion_split' (b := (s.sp + 616#64)) (N := 256) (n := 64) (k := 192)
      (b' := (s.sp + 680#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memset hms u (s.sp + 680#64) 0#8 192 (by decide)
    (((s.sp + 160#64) ↦₆₄ dp) ∗
       ((s.sp + 140#64) ↦₃₂ (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8)))) ∗
       ((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗
       ((s.sp + 172#64) ↦₃₂ BitVec.ofNat 32 dig) ∗
       ((s.sp + 176#64) ↦₆₄ BitVec.ofNat 64 i) ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 len) ∗ memRegion (s.sp + 616#64) 64 ∗ F) _ target post up ur ua u30 u0 (by rw [State.readReg32,u1];rfl) u2 ?_)
  · frame_perm
  intro t tp tr ta ts c _
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us)
    (c.1.trans u19) (c.2.2.2.1.trans u22)
    (ku.trans (KeepRegsV.mono (by decide) (Signing.saved c))))
  frame_perm

end Harness.Sha2.Sign32
