import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24LayerStep
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Vfy24LayerTail
import Harness.Sha2.Vfy24LayerCall
import Harness.Shake.Sign16Layer
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude


open Harness.Shake.Sign16 (VJ VJg vj_empty vjg_full vjg_put vjg_grow vj_room vj_put ult_nat)
private theorem room1 (lo r : Nat) (hf : lo+ (122000*r + 122000) ≤ 0x1000000) :
    lo+122000 ≤ 0x1000000 := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) _) hf
private theorem room2 (lo ou r : Nat) (hf : lo+(122000*r + 122000) ≤ 0x1000000)
    (hi : ou ≤ lo+122000) : ou+122000*r ≤ 0x1000000 := by omega
private theorem room3 (lo ou ot r : Nat) (a : ou ≤ lo + 122000) (b : ot ≤ ou+122000*r) :
    ot ≤ lo+(122000*r+122000) := by omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
/-- Each iteration consumes at most 14000 bytes of scratch arena and
108000 bytes for a move of the growing signature. -/
theorem runLayers (hms : MemsetOk) (hmc : MemcpyOk) (pk sk : List (BitVec 8)) (hpk : pk.length = 24) (hsk : sk.length = 24)
    (d hp : Nat) (hp0 : 0 < hp) (hh : hp ≤ 9) (hd : d ≤ 22) (r : Nat) :
    ∀ (s : State) (x : HtState) (L cap : Nat) (ptr : BitVec 64) (lo : Nat)
      (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    L+r=d → L<d → inBounds x hp L → VJg (1224+24*hp) cap x.1.length → lo+122000*r ≤ 0x1000000 →
    s.pc = 0x21c168#64 → s.status = .Running → s.spAligned = true → HTRegs s x hp d L ptr →
    (∀ (t : State) (y : HtState) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat) (J : SepProp),
      y = ((List.range' L r).foldl (hypertreeStep pk sk hp d) x) → inBounds y hp d → VJg (1224+24*hp) cap1 y.1.length →
      lo ≤ off1 → off1 ≤ lo+122000*r →
      t.pc = 0x21cb98#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → HTRegs t y hp d d ptr1 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (HTMem s.sp pk sk y hp d cap1 ptr1 off1 ∗ J ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (HTMem s.sp pk sk x hp d cap ptr lo ∗ F) post := by
  induction r with
  | zero => intro s x L cap ptr lo F target post c hd';omega
  | succ r ih =>
    intro s x L cap ptr lo F target post c hL hb hv hf hpc hrun hal hr next
    rw [Nat.mul_succ] at hf
    refine oneLayer hms hmc s pk sk hpk hsk x L d hp hp0 hh hL hd hb cap ptr lo hv
      (room1 lo r hf) F target post hpc hrun hal hr ?_
    intro u cu pu ou J vu low high up ur ua us hu ku
    have ub := boundsStep pk sk hp d L x hb
    simp only [List.range'_succ,List.foldl_cons,Nat.mul_succ] at next
    by_cases done : L+1=d
    · have z : r=0 := by omega
      subst r
      rw [ite_eq_left done] at up
      rw [done] at hu ub
      exact next u _ cu pu ou J rfl ub vu low (by simpa using high) up ur ua us hu ku
    · rw [ite_eq_right done] at up
      refine Harness.Sha2.Sched.pre_eq ?_ (ih u _ (L+1) cu pu ou (J ∗ F) target post (by omega)
        (by omega) ub vu (room2 lo ou r hf high) up ur ua hu ?_)
      · rw [us]
      intro t y ct pt ot J1 eq by1 vt l1 h1 tp tr ta ts ht kt
      refine Harness.Sha2.Sched.pre_eq ?_ (next t y ct pt ot (J1 ∗ J) eq by1 vt (Nat.le_trans low l1) (room3 lo ou ot r high h1)
        tp tr ta (ts.trans us) ht (kt.trans ku))
      rw [us,sepConj_assoc J1]

end Harness.Sha2.Sign24
