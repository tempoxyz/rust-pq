import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Body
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
import Harness.Sha2.PrfMsg24Ok
import Harness.Sha2.Vfy24MessageCall
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude


open Harness.Sha2.Vfy24 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')

theorem rLength (p : Spec.Params) (v : Profile p) (key rand msg : List (BitVec 8)) :
    (Spec.PRFmsg p key rand msg).length = 24 := by
  rw [Spec.PRFmsg,v.family,v.n]
  change ((Spec.hmacSha512 key (rand ++ msg)).take 24).length = 24
  simp only [List.length_take,Spec.hmacSha512,Mgf.sha512_len]
  rfl

theorem callPRF (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (p : Spec.Params) (v : Profile p)
    (dst pm : BitVec 64) (key rand msg : List (BitVec 8)) (off : Nat)
    (hkey : key.length = 24) (hrand : rand.length = 24) (hm : 0 < msg.length) (hf : off+msg.length+2304 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21d228#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (lr : s.readReg64 .lr = 0x21bf74#64)
    (x0 : s.readReg64 (.gpr 0#5) = dst)
    (x1 : s.readReg64 (.gpr 1#5) = pm)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (next : ∀ (t : State) (hi : Nat), hi ≤ off+(msg.length+1152) →
      t.pc = 0x21bf74#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → CalleeSavedPreserved s t →
      SepWP Harness.Text.textProg target t
      (C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (0x124465a#64 ↦ₛ key) ∗
       (0x12446a2#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       Work s.sp ∗
       (dst ↦ₛ (Spec.PRFmsg p key rand msg)) ∗
       memRegion (newPtr1 off) (hi-off) ∗
       HeapAt hi ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (0x124465a#64 ↦ₛ key) ∗
       (0x12446a2#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       Work s.sp ∗
       memRegion dst 24 ∗
       HeapAt off ∗ F) post := by
  rw [splitWork _ 2352 (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.call_subroutine_frame (PrfMsg24.prfMsg24_ok hms hmc)
    (P := C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (0x124465a#64 ↦ₛ key) ∗
       (0x12446a2#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       stackFrameAt s.sp 2352 ∗
       memRegion dst 24 ∗
       HeapAt off ∗ stackFrameAt (s.sp - BitVec.ofNat 64 2352) (20480 - 2352) ∗ F)
    (x := (dst,pm,key,rand,msg,off)) (F := stackFrameAt (s.sp - BitVec.ofNat 64 2352) (20480 - 2352) ∗ F)
    hpc hrun hal lr ?_ ?_ ?_ ?_)
  · frame_perm
  · intro R h
    simp only [PrfMsg24.prfMsg24Spec]
    rw [sepConj_assoc,satisfies_pure_sepConj]
    exact ⟨⟨x0,x1,x2,hkey,hrand,hm,hf⟩,by simpa only [sepConj_assoc] using h⟩
  · intro R sf _ h;simp only [PrfMsg24.prfMsg24Spec,satisfies_pure_sepConj] at h;exact h.1
  · intro R code sf _ h;simp only [PrfMsg24.prfMsg24Spec,satisfies_pure_sepConj] at h;exact h.1
  · intro t tp tr ts ct
    have ta : t.spAligned = true := by unfold State.spAligned at *;rw [ts];exact hal
    simp only [PrfMsg24.prfMsg24Spec, Buf.spent,sepExists_sepConj_left,sepExists_sepConj_right,sepConj_assoc]
    refine SepWP.exists_elim fun hi => ?_
    rw [PrfMsg24.reference p v.family v.n key rand msg hkey]
    refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.pure_elim (P := C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (0x124465a#64 ↦ₛ key) ∗
       (0x12446a2#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       Work s.sp ∗
       (dst ↦ₛ (Spec.PRFmsg p key rand msg)) ∗
       memRegion (newPtr1 off) (hi-off) ∗
       HeapAt hi ∗ F)
      (fun h : off ≤ hi ∧ hi ≤ 0x1000000 ∧ hi ≤ off+(msg.length+1152) =>
        next t hi h.2.2 tp tr ta ts ct))
    rw [splitWork _ 2352 (by decide)]
    unfold HeapAt
    frame_perm

end Harness.Sha2.Sign24
