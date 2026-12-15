import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Body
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
import Harness.Sha2.Vfy16Forest
import Harness.Shake.Sign16Blk3
import Harness.Sha2.PrfMsg16Ok
import Harness.Sha2.Vfy16MessageCall
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude


open Harness.Sha2.Vfy16 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')

theorem rLength (p : Spec.Params) (v : Profile p) (key rand msg : List (BitVec 8)) :
    (Spec.PRFmsg p key rand msg).length = 16 := by
  rw [Spec.PRFmsg,v.family,v.n]
  change ((Spec.hmacSha256 key (rand ++ msg)).take 16).length = 16
  simp only [List.length_take,Spec.hmacSha256,HMsg16.hashSize]
  rfl

theorem callPRF (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (p : Spec.Params) (v : Profile p)
    (dst pm : BitVec 64) (key rand msg : List (BitVec 8)) (off : Nat)
    (hkey : key.length = 16) (hrand : rand.length = 16) (hm : 0 < msg.length) (hf : off+msg.length+2304 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x215510#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (lr : s.readReg64 .lr = 0x2143e4#64)
    (x0 : s.readReg64 (.gpr 0#5) = dst)
    (x1 : s.readReg64 (.gpr 1#5) = pm)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (next : ∀ (t : State) (hi : Nat), hi ≤ off+(msg.length+1152) →
      t.pc = 0x2143e4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → CalleeSavedPreserved s t →
      SepWP Harness.Text.textProg target t
      (PrfMsg16.ShiftTables ∗
       KTab ∗
       (0x1244652#64 ↦ₛ key) ∗
       (0x1244682#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       Work s.sp ∗
       (dst ↦ₛ (Spec.PRFmsg p key rand msg)) ∗
       memRegion (newPtr1 off) (hi-off) ∗
       HeapAt hi ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (PrfMsg16.ShiftTables ∗
       KTab ∗
       (0x1244652#64 ↦ₛ key) ∗
       (0x1244682#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       Work s.sp ∗
       memRegion dst 16 ∗
       HeapAt off ∗ F) post := by
  rw [splitWork _ 1760 (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.call_subroutine_frame (PrfMsg16.prfMsg16_ok hms hmc)
    (P := PrfMsg16.ShiftTables ∗
       KTab ∗
       (0x1244652#64 ↦ₛ key) ∗
       (0x1244682#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       stackFrameAt s.sp 1760 ∗
       memRegion dst 16 ∗
       HeapAt off ∗ stackFrameAt (s.sp - BitVec.ofNat 64 1760) (20480 - 1760) ∗ F)
    (x := (dst,pm,key,rand,msg,off)) (F := stackFrameAt (s.sp - BitVec.ofNat 64 1760) (20480 - 1760) ∗ F)
    hpc hrun hal lr ?_ ?_ ?_ ?_)
  · frame_perm
  · intro R h
    simp only [PrfMsg16.prfMsg16Spec]
    rw [sepConj_assoc,satisfies_pure_sepConj]
    exact ⟨⟨x0,x1,x2,hkey,hrand,hm,hf⟩,by simpa only [sepConj_assoc] using h⟩
  · intro R sf _ h;simp only [PrfMsg16.prfMsg16Spec,satisfies_pure_sepConj] at h;exact h.1
  · intro R code sf _ h;simp only [PrfMsg16.prfMsg16Spec,satisfies_pure_sepConj] at h;exact h.1
  · intro t tp tr ts ct
    have ta : t.spAligned = true := by unfold State.spAligned at *;rw [ts];exact hal
    simp only [PrfMsg16.prfMsg16Spec, Buf.spent,sepExists_sepConj_left,sepExists_sepConj_right,sepConj_assoc]
    refine SepWP.exists_elim fun hi => ?_
    rw [PrfMsg16.reference p v.family v.n key rand msg hkey]
    refine Harness.Sha2.Sched.pre_eq ?_ (SepWP.pure_elim (P := PrfMsg16.ShiftTables ∗
       KTab ∗
       (0x1244652#64 ↦ₛ key) ∗
       (0x1244682#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       Work s.sp ∗
       (dst ↦ₛ (Spec.PRFmsg p key rand msg)) ∗
       memRegion (newPtr1 off) (hi-off) ∗
       HeapAt hi ∗ F)
      (fun h : off ≤ hi ∧ hi ≤ 0x1000000 ∧ hi ≤ off+(msg.length+1152) =>
        next t hi h.2.2 tp tr ta ts ct))
    rw [splitWork _ 1760 (by decide)]
    unfold HeapAt PrfMsg16.ShiftTables
    frame_perm

end Harness.Sha2.Sign16
