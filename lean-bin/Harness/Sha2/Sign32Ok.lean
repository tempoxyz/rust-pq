import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Opening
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
import Harness.MemOpsProof
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude


open Harness.Sha2.Vfy32 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')

/-- The four n-byte key blocks in the ABI are exactly the blocks of Algorithm 19. -/
theorem separateKey (p : Spec.Params) (v : Profile p) (priv : List (BitVec 8)) (h : priv.length = 128) :
    (∀ i : Nat, i < 4 → (Spec.block p priv i).length = 32) ∧
    (0x1244642#64 ↦ₛ priv) =
      (0x1244642#64 ↦ₛ (Spec.block p priv 0)) ∗
       (0x1244662#64 ↦ₛ (Spec.block p priv 1)) ∗
       (0x1244682#64 ↦ₛ (Spec.block p priv 2)) ∗
       (0x12446a2#64 ↦ₛ (Spec.block p priv 3)) := by
  constructor
  · intro i hi
    rw [Spec.block,v.n,List.length_take,List.length_drop]
    omega
  · rw [pointsToBytes_partition 0x1244642#64 priv 32 (by omega),
      pointsToBytes_partition (0x1244642#64 + BitVec.ofNat 64 32) (priv.drop 32) 32 (by simp;omega),
      pointsToBytes_partition (0x1244642#64 + BitVec.ofNat 64 32 + BitVec.ofNat 64 32)
        ((priv.drop 32).drop 32) 32 (by simp;omega),List.drop_drop,List.drop_drop]
    simp only [Spec.block,v.n,List.drop_zero,Nat.reduceMul,Nat.reduceAdd,BitVec.reduceAdd]
    rw [List.take_of_length_le (l := priv.drop 96) (by simp;omega)]

/-- Entry to the linked SHA-2 internal signer. The key, additional randomness and message
are arbitrary; the caller has already prefixed the context to the message. -/
def sign32SpecAt (p : Spec.Params) : Arm64.Spec (BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (out,P,pm,msg,priv,rand,off) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = P ∧
      s0.readReg64 (.gpr 2#5) = pm ∧ s0.readReg64 (.gpr 3#5) = BitVec.ofNat 64 msg.length ∧
      Profile p ∧ priv.length = 128 ∧ rand.length = 32 ∧ 0 < msg.length ∧
      p.sigBytes < 65536 ∧ off+msg.length+3000000 ≤ 0x1000000⌝ ∗
      Shake.Vfy16.PrmR P 32 p.m p.h p.d p.hp p.a p.k ∗
       (pm ↦ₛ msg) ∗
       (0x1244642#64 ↦ₛ priv) ∗
       (0x12446c2#64 ↦ₛ rand) ∗
       memRegion out 24 ∗
       Constants ∗
       HeapAt off ∗
       stackFrameAt s0.sp 25520
  post := fun (out,_,_,msg,priv,rand,_) s0 _ =>
    Shake.Sign16.OutSig out s0.sp (Spec.slhSignInternal p msg priv rand)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 35000000 in
theorem sign32_ok (p : Spec.Params) :
    subroutine_ok Harness.Text.textProg 0x22310c#64 (sign32SpecAt p) := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out,P,pm,msg,priv,rand,off⟩ R s0 hp hr hm ha
  simp only [sign32SpecAt] at hm
  rw [sepConj_assoc,satisfies_pure_sepConj] at hm
  obtain ⟨⟨x0,x1,x2,x3,v,hpriv,hrand,hm0,hsz,hb⟩,mem⟩ := hm
  obtain ⟨len,key⟩ := separateKey p v priv hpriv
  refine ⟨_,mem,?_⟩
  refine Harness.Sha2.Sched.pre_eq ?_ (openSigner s0 (Shake.Vfy16.PrmR P 32 p.m p.h p.d p.hp p.a p.k ∗
       (pm ↦ₛ msg) ∗
       (0x1244642#64 ↦ₛ priv) ∗
       (0x12446c2#64 ↦ₛ rand) ∗
       memRegion out 24 ∗
       Constants ∗
       HeapAt off) _ _ hp hr ha ?_)
  · frame_perm
  intro s sp sr sa ss s0r s1r s2r s3r cs
  refine Harness.Sha2.Sched.pre_eq ?_ (readKey s P out pm (Spec.block p priv 0) msg (len 0 (by decide))
    (Shake.Xmss16.Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) ∗
       ((s0.sp - 112#64) ↦₆₄ (BitVec.truncate 64 (s0.readVReg128 8#5))) ∗ Padding s.sp ∗ Scratch s.sp ∗
       memRegion (s.sp + 288#64) 32 ∗
       memRegion (s.sp + 320#64) 24 ∗
       Work s.sp ∗ Shake.Vfy16.PrmR P 32 p.m p.h p.d p.hp p.a p.k ∗
       (pm ↦ₛ msg) ∗
       (0x1244682#64 ↦ₛ (Spec.block p priv 2)) ∗
       (0x12446a2#64 ↦ₛ (Spec.block p priv 3)) ∗
       (0x1244662#64 ↦ₛ (Spec.block p priv 1)) ∗
       (0x12446c2#64 ↦ₛ rand) ∗
       memRegion out 24 ∗
       Constants ∗
       HeapAt off) _ _ sp sr sa
    (s0r.trans x0) (s1r.trans x1) (s2r.trans x2) (s3r.trans x3) ?_)
  · rw [key];frame_perm
  intro u up ur ua us lr u0 u1 u2 u23 u22 u19 u21 u20 cu
  refine Harness.Sha2.Sched.pre_eq ?_ (fromPRF MemOpsProof.memset_ok MemOpsProof.memcpy_ok u
    p v P out pm (Spec.block p priv 0) (Spec.block p priv 1) (Spec.block p priv 2) (Spec.block p priv 3) rand msg off
    (len 0 (by decide)) (len 1 (by decide)) (len 2 (by decide)) (len 3 (by decide))
    hrand hm0 hsz hb (Shake.Xmss16.Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) ∗
       ((s0.sp - 112#64) ↦₆₄ (BitVec.truncate 64 (s0.readVReg128 8#5))) ∗
       Padding s.sp ∗
       (0x1244642#64 ↦ₛ (Spec.block p priv 0))) _ _ up ur ua lr
    (by rw [us];exact u0) u1 u2 u23 u22 u19 u21 u20 ?_)
  · rw [us];frame_perm
  intro w C pos J size c room wp0 wr wa ws cw
  have vw : (calleeSavedVRegs w).2 = (calleeSavedVRegs s0).2 :=
    cw.trans (congrArg Prod.snd (cu.trans cs))
  have sw : w.sp = s0.sp - 5040#64 := ws.trans (us.trans ss)
  let extra := J ∗ Padding s.sp ∗ (0x1244642#64 ↦ₛ (Spec.block p priv 0))
  refine Harness.Sha2.Sched.pre_eq ?_ (finish s0 w
    ((out ↦₆₄ BitVec.ofNat 64 C) ∗
       ((out + 8#64) ↦₆₄ newPtr1 pos) ∗
       ((out + 16#64) ↦₆₄ BitVec.ofNat 64 ((Spec.slhSignInternal p msg priv rand).length)) ∗
       (newPtr1 pos ↦ₛ (Spec.slhSignInternal p msg priv rand)) ∗
       extra) _ wp0 wr wa sw vw ?_)
  · unfold extra
    change _ = (out ↦₆₄ BitVec.ofNat 64 C) ∗
       ((out + 8#64) ↦₆₄ newPtr1 pos) ∗
       ((out + 16#64) ↦₆₄ BitVec.ofNat 64 ((Spec.slhSignInternal p msg priv rand).length)) ∗
       (newPtr1 pos ↦ₛ (Spec.slhSignInternal p msg priv rand)) ∗
       J ∗ Shake.Xmss16.Saved s0.sp (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) ∗
       ((s0.sp - 112#64) ↦₆₄ (BitVec.truncate 64 (s0.readVReg128 8#5))) ∗
       Padding s.sp ∗
       (0x1244642#64 ↦ₛ (Spec.block p priv 0))
    frame_perm
  intro t _ _ ts ct
  refine ⟨fun h => Satisfies.mono (sepConj_mono_left ?_) h,ts,ct⟩
  exact resultRegion s0 out (Spec.slhSignInternal p msg priv rand) C pos size c room extra

end Harness.Sha2.Sign32
