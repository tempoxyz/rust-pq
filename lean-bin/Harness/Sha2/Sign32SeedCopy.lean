import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Address
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
import Harness.Sha2.Vfy32Forest
import Harness.Shake.Sign16Blk3
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude


open Harness.Sha2.Vfy32 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')
set_option maxRecDepth 16000 in
set_option maxHeartbeats 13000000 in
theorem initSeed (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk : List (BitVec 8)) (hpk : pk.length = 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x2245b4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = 0x2232d4#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 376#64))
    (x1 : s.readReg64 (.gpr 1#5) = 0x1244682#64)
    (next : ∀ (t : State) (J : SepProp), t.pc = 0x2232d4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 472#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 376#64) ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Kg32.IV ∗
       Work s.sp ∗
       J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 376#64) 128 ∗
       (0x1244682#64 ↦ₛ pk) ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Kg32.IV ∗
       Work s.sp ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (Kg32.call_seed (SeedCtx32.seed_ctx_ok hms hmc)
    s (s.sp + 376#64) 0x1244682#64 s.sp pk hpk (stackFrameAt (s.sp - BitVec.ofNat 64 1952) (20480 - 1952) ∗ F)
    0x2232d4#64 target post hpc hrun hal rfl hlr x0 x1 ?_)
  · rw [splitWork s.sp 1952 (by decide),Shared];frame_perm
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t ((0x1244682#64 ↦ₛ pk) ∗
       ((s.sp + 440#64) ↦ₛ pk)) tp tr ta ts (Signing.saved ct))
  rw [splitWork s.sp 1952 (by decide),seedBytes_split (s.sp + 376#64) pk hpk,Shared]
  simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem copyView (s : State) (T i hp k : Nat) (out : BitVec 64)
    (hk : 2 ≤ k) (hk' : k ≤ 35) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x2232d4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k)
    (x24 : s.readReg64 (.gpr 24#5) = ~~~(BitVec.ofNat 64 (2^hp-1)))
    (x22 : s.readReg64 (.gpr 22#5) = out)
    (next : ∀ (t : State) (pad : BitVec 32), t.pc = 0x2236e0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 344#64) ↦₆₄ BitVec.ofNat 64 T) ∗
       ((s.sp + 352#64) ↦₃₂ 0#32) ∗
       ((s.sp + 356#64) ↦₃₂ 3#32) ∗
       ((s.sp + 360#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 560#64) ↦₆₄ BitVec.ofNat 64 T) ∗
       ((s.sp + 568#64) ↦₃₂ 0#32) ∗
       ((s.sp + 572#64) ↦₃₂ 3#32) ∗
       ((s.sp + 576#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 616#64) ↦₆₄ 0#64) ∗
       ((s.sp + 624#64) ↦₆₄ 4#64) ∗
       ((s.sp + 632#64) ↦₆₄ 0#64) ∗
       ((s.sp + 40#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       ((s.sp + 48#64) ↦₆₄ out) ∗
       ((s.sp + 364#64) ↦₃₂ 0#32) ∗
       ((s.sp + 580#64) ↦₃₂ 0#32) ∗
       ((s.sp + 368#64) ↦₆₄ (pad ++ 0#32)) ∗
       ((s.sp + 584#64) ↦₆₄ (pad ++ 0#32)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 344#64) ↦₆₄ BitVec.ofNat 64 T) ∗
       ((s.sp + 352#64) ↦₆₄ 0x300000000#64) ∗
       ((s.sp + 360#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 364#64) ↦₃₂ 0#32) ∗
       ((s.sp + 368#64) ↦₃₂ 0#32) ∗
       memRegion (s.sp + 372#64) 4 ∗
       memRegion (s.sp + 560#64) 8 ∗
       memRegion (s.sp + 568#64) 8 ∗
       memRegion (s.sp + 576#64) 8 ∗
       memRegion (s.sp + 584#64) 8 ∗
       memRegion (s.sp + 616#64) 8 ∗
       memRegion (s.sp + 624#64) 8 ∗
       memRegion (s.sp + 632#64) 8 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 48#64) 8 ∗ F) post := by
  rw [memRegion_four (s.sp + 372#64)]
  simp only [sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun pad => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (duplicateAddress s T i hp k pad out hk hk' F target post hpc hrun hal x26 x24 x22 ?_)
  · rw [Shake.Sign16.split32 (s.sp + 360#64),Shake.Sign16.split32 (s.sp + 368#64)]
    simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro t tp tr ta ts kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t pad tp tr ta ts kt)
  rw [Shake.Sign16.typ_eq]
  rw [Shake.Sign16.split32 (s.sp + 352#64),Shake.Sign16.split32 (s.sp + 360#64),
      Shake.Sign16.split32 (s.sp + 568#64),Shake.Sign16.split32 (s.sp + 576#64)]
  simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm

end Harness.Sha2.Sign32
