import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Address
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
import Harness.Sha2.Vfy24Forest
import Harness.Shake.Sign16Blk3
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude


open Harness.Sha2.Vfy24 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')
set_option maxRecDepth 16000 in
set_option maxHeartbeats 13000000 in
theorem initSeed (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk : List (BitVec 8)) (hpk : pk.length = 24) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21d8e4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = 0x21c070#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 496#64))
    (x1 : s.readReg64 (.gpr 1#5) = 0x1244672#64)
    (next : ∀ (t : State) (J : SepProp), t.pc = 0x21c070#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 560#64) ↦ₛ enc32 (seedSt pk)) ∗
       ((s.sp + 496#64) ↦ₛ C512.enc64 (seedSt512 pk)) ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Kg24.IV ∗
       Work s.sp ∗
       J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 496#64) 120 ∗
       (0x1244672#64 ↦ₛ pk) ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Kg24.IV ∗
       Work s.sp ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (Kg24.call_seed (SeedCtx24.seed_ctx_ok hms hmc)
    s (s.sp + 496#64) 0x1244672#64 s.sp pk hpk (stackFrameAt (s.sp - BitVec.ofNat 64 1936) (20480 - 1936) ∗ F)
    0x21c070#64 target post hpc hrun hal rfl hlr x0 x1 ?_)
  · rw [splitWork s.sp 1936 (by decide),Shared];frame_perm
  intro t tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t ((0x1244672#64 ↦ₛ pk) ∗
       ((s.sp + 592#64) ↦ₛ pk)) tp tr ta ts (Signing.saved ct))
  rw [splitWork s.sp 1936 (by decide),seedBytes_split (s.sp + 496#64) pk,Shared]
  simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem copyView (s : State) (T i hp k : Nat)
    (hk : 2 ≤ k) (hk' : k ≤ 35) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21c070#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp)
    (next : ∀ (t : State) (pad : BitVec 32), t.pc = 0x21caf4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 464#64) ↦₆₄ BitVec.ofNat 64 T) ∗
       ((s.sp + 472#64) ↦₃₂ 0#32) ∗
       ((s.sp + 476#64) ↦₃₂ 3#32) ∗
       ((s.sp + 480#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 688#64) ↦₆₄ BitVec.ofNat 64 T) ∗
       ((s.sp + 696#64) ↦₃₂ 0#32) ∗
       ((s.sp + 700#64) ↦₃₂ 3#32) ∗
       ((s.sp + 704#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 4976#64) ↦₆₄ 0#64) ∗
       ((s.sp + 4984#64) ↦₆₄ 4#64) ∗
       ((s.sp + 4992#64) ↦₆₄ 0#64) ∗
       ((s.sp + 248#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       ((s.sp + 484#64) ↦₃₂ 0#32) ∗
       ((s.sp + 708#64) ↦₃₂ 0#32) ∗
       ((s.sp + 488#64) ↦₆₄ (pad ++ 0#32)) ∗
       ((s.sp + 712#64) ↦₆₄ (pad ++ 0#32)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 464#64) ↦₆₄ BitVec.ofNat 64 T) ∗
       ((s.sp + 472#64) ↦₆₄ 0x300000000#64) ∗
       ((s.sp + 480#64) ↦₃₂ BitVec.ofNat 32 i) ∗
       ((s.sp + 484#64) ↦₃₂ 0#32) ∗
       ((s.sp + 488#64) ↦₃₂ 0#32) ∗
       memRegion (s.sp + 492#64) 4 ∗
       memRegion (s.sp + 688#64) 8 ∗
       memRegion (s.sp + 696#64) 8 ∗
       memRegion (s.sp + 704#64) 8 ∗
       memRegion (s.sp + 712#64) 8 ∗
       memRegion (s.sp + 4976#64) 8 ∗
       memRegion (s.sp + 4984#64) 8 ∗
       memRegion (s.sp + 4992#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗ F) post := by
  rw [memRegion_four (s.sp + 492#64)]
  simp only [sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun pad => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (duplicateAddress s T i hp k pad hk hk' F target post hpc hrun hal x27 x20 ?_)
  · rw [Shake.Sign16.split32 (s.sp + 480#64),Shake.Sign16.split32 (s.sp + 488#64)]
    simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm
  intro t tp tr ta ts kt
  refine Harness.Sha2.Sched.pre_eq ?_ (next t pad tp tr ta ts kt)
  rw [Shake.Sign16.typ_eq]
  rw [Shake.Sign16.split32 (s.sp + 472#64),Shake.Sign16.split32 (s.sp + 480#64),
      Shake.Sign16.split32 (s.sp + 696#64),Shake.Sign16.split32 (s.sp + 704#64)]
  simp only [BitVec.add_assoc,BitVec.reduceAdd];frame_perm

end Harness.Sha2.Sign24
