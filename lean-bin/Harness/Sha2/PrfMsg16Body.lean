import Harness.Sha2.PrfMsg16Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg16Enter
import Harness.Sha2.PrfMsg16Engine
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem scratch (off c : Nat) (rand msg : List (BitVec 8)) (ha : rand.length = 16)
    (capL : 16+msg.length ≤ c) (capH : c ≤ 32+msg.length) (hf : off+msg.length+2304 ≤ 0x1000000) :
    ((newPtr1 off) ↦ₛ rand) ∗
       ((newPtr1 (off+16)) ↦ₛ (rand ++ msg)) ∗
       memRegion ((newPtr1 (off+16)) + BitVec.ofNat 64 (16+msg.length)) (c-(16+msg.length)) ∗
       SF256.HeapPost (off+16+c) ⊢ Buf.spent off (msg.length+1152) := by
  refine Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length ha)) ?_
  have h := Buf.finishPrefix off (off+16) c (msg.length+1152) (rand ++ msg) (16+msg.length)
    (by omega) (by rw [List.length_append,ha]) capL (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at h
  exact h

set_option maxHeartbeats 15000000 in
theorem body (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (out pm : BitVec 64) (key rand msg : List (BitVec 8)) (off : Nat)
    (hk : key.length = 16) (ha : rand.length = 16) (hp : 0 < msg.length)
    (hf : off+msg.length+2304 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21687c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (lr : s.readReg64 .lr = 0x21555c#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 88#64))
    (x1 : s.readReg64 (.gpr 1#5) = 0#64)
    (x2 : s.readReg64 (.gpr 2#5) = 16#64)
    (x3 : s.readReg64 (.gpr 3#5) = 1#64)
    (x4 : s.readReg64 (.gpr 4#5) = 1#64)
    (x22 : s.readReg64 (.gpr 22#5) = pm)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 msg.length)
    (next : ∀ t : State, t.pc = 0x215ce4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion s.sp 56 ∗
       memRegion (s.sp + 64#64) 24 ∗
       memRegion (s.sp + 112#64) 832 ∗
       ((s.sp + 56#64) ↦₆₄ out) ∗
       (0x1244652#64 ↦ₛ key) ∗
       (0x1244682#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       ShiftTables ∗ KTab ∗
       stackFrameAt s.sp 720 ∗
       (out ↦ₛ ((SF256.digest (Spec.SHA256.compress (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x5c#8 key)) (lastBlock (SF256.sha256From (Spec.SHA256.compress Spec.SHA256.H0 (mask 0x36#8 key)) 64 (rand ++ msg))))).take 16)) ∗
       memRegion (s.sp + 88#64) 24 ∗
       Buf.spent off (msg.length+1152) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 56 ∗
       memRegion (s.sp + 64#64) 24 ∗
       memRegion (s.sp + 112#64) 832 ∗
       ((s.sp + 56#64) ↦₆₄ out) ∗
       (0x1244652#64 ↦ₛ key) ∗
       (0x1244682#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       ShiftTables ∗ KTab ∗
       stackFrameAt s.sp 720 ∗
       memRegion out 16 ∗
       ((s.sp + 88#64) ↦₆₄ 0#64) ∗
       ((s.sp + 96#64) ↦₆₄ 1#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0#64) ∗
       HeapAt off ∗ F) post := by
  have div : stackFrameAt s.sp 720 = _ := stackFrameAt_split s.sp 112 608
  refine Harness.Sha2.Sched.pre_eq ?_ (fill s hmc pm rand msg off ha hp (by omega)
    (memRegion s.sp 56 ∗
       memRegion (s.sp + 64#64) 24 ∗
       memRegion (s.sp + 112#64) 832 ∗
       ((s.sp + 56#64) ↦₆₄ out) ∗
       (0x1244652#64 ↦ₛ key) ∗
       ShiftTables ∗ KTab ∗
       memRegion out 16 ∗
       stackFrameAt (s.sp - 112#64) 608 ∗ F) target post hpc hrun hal lr x0 x1 x2 x3 x4 x22 x21 ?_)
  · rw [div];frame_perm
  intro u c up ur ua us capL capH u21 u20 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (engine u hms hmc key (rand ++ msg) (newPtr1 (off+16))
    msg.length (off+16+c) hk (by rw [List.length_append,ha]) (by omega) (by omega)
    out (((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 c) ∗
       ((s.sp + 104#64) ↦₆₄ 16#64) ∗
       ((newPtr1 off) ↦ₛ rand) ∗
       memRegion ((newPtr1 (off+16)) + BitVec.ofNat 64 (16+msg.length)) (c-(16+msg.length)) ∗
       (0x1244682#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗ F) target post up ur ua  u21 u20 ?_)
  · rw [us,div];frame_perm
  intro t tp tr ta ts kt
  rw [us] at ts ⊢
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts (kt.trans ku))
  refine Mgf.ent1 (by sep_focus) (scratch off c rand msg ha capL capH hf) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 88#64) (BitVec.ofNat 64 c)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 96#64) (newPtr1 (off+16))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 104#64) 16#64) ?_
  rw [memRegion_split' (b := (s.sp + 88#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 96#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.PrfMsg16
