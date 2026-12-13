import Harness.Sha2.PrfMsg24Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg24Enter
import Harness.Sha2.PrfMsg24Engine
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg24
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem scratch (off c : Nat) (rand msg : List (BitVec 8)) (ha : rand.length = 24)
    (capL : 24+msg.length ≤ c) (capH : c ≤ 48+msg.length) (hf : off+msg.length+2304 ≤ 0x1000000) :
    ((newPtr1 off) ↦ₛ rand) ∗
       ((newPtr1 (off+24)) ↦ₛ (rand ++ msg)) ∗
       memRegion ((newPtr1 (off+24)) + BitVec.ofNat 64 (24+msg.length)) (c-(24+msg.length)) ∗
       SF.HeapPost (off+24+c) ⊢ Buf.spent off (msg.length+1152) := by
  refine Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length ha)) ?_
  have h := Buf.finishPrefix off (off+24) c (msg.length+1152) (rand ++ msg) (24+msg.length)
    (by omega) (by rw [List.length_append,ha]) capL (by omega) (by omega)
  rw [Nat.add_sub_cancel_left] at h
  exact h

set_option maxHeartbeats 15000000 in
theorem body (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (out pm : BitVec 64) (key rand msg : List (BitVec 8)) (off : Nat)
    (hk : key.length = 24) (ha : rand.length = 24) (hp : 0 < msg.length)
    (hf : off+msg.length+2304 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21687c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (lr : s.readReg64 .lr = 0x21d26c#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 40#64))
    (x1 : s.readReg64 (.gpr 1#5) = 0#64)
    (x2 : s.readReg64 (.gpr 2#5) = 24#64)
    (x3 : s.readReg64 (.gpr 3#5) = 1#64)
    (x4 : s.readReg64 (.gpr 4#5) = 1#64)
    (x22 : s.readReg64 (.gpr 22#5) = pm)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length)
    (x19 : s.readReg64 (.gpr 19#5) = out)
    (next : ∀ t : State, t.pc = 0x21d4e0#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [24#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion s.sp 40 ∗
       memRegion (s.sp + 64#64) 576 ∗
       (0x124465a#64 ↦ₛ key) ∗
       (0x12446a2#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       (out ↦ₛ ((SF.digest (Spec.SHA512.compress (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)) (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 (rand ++ msg))))).take 24)) ∗
       memRegion (s.sp + 40#64) 24 ∗
       Buf.spent off (msg.length+1152) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 40 ∗
       memRegion (s.sp + 64#64) 576 ∗
       (0x124465a#64 ↦ₛ key) ∗
       (0x12446a2#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       memRegion out 24 ∗
       ((s.sp + 40#64) ↦₆₄ 0#64) ∗
       ((s.sp + 48#64) ↦₆₄ 1#64) ∗
       ((s.sp + 56#64) ↦₆₄ 0#64) ∗
       HeapAt off ∗ F) post := by
  have div : stackFrameAt s.sp 1648 = _ := stackFrameAt_split s.sp 112 1536
  refine Harness.Sha2.Sched.pre_eq ?_ (fill s hmc pm rand msg off ha hp (by omega)
    (memRegion s.sp 40 ∗
       memRegion (s.sp + 64#64) 576 ∗
       (0x124465a#64 ↦ₛ key) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion out 24 ∗
       stackFrameAt (s.sp - 112#64) 1536 ∗ F) target post hpc hrun hal lr x0 x1 x2 x3 x4 x22 x20 ?_)
  · rw [div];frame_perm
  intro u c up ur ua us capL capH u20 u21 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (engine u hms hmc key (rand ++ msg) (newPtr1 (off+24))
    msg.length (off+24+c) hk (by rw [List.length_append,ha]) (by omega) (by omega)
    out (((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 c) ∗
       ((s.sp + 56#64) ↦₆₄ 24#64) ∗
       ((newPtr1 off) ↦ₛ rand) ∗
       memRegion ((newPtr1 (off+24)) + BitVec.ofNat 64 (24+msg.length)) (c-(24+msg.length)) ∗
       (0x12446a2#64 ↦ₛ rand) ∗
       (pm ↦ₛ msg) ∗ F) target post up ur ua ((ku.1 19#5 (by decide)).trans x19) u20 u21 ?_)
  · rw [us,div];frame_perm
  intro t tp tr ta ts kt
  rw [us] at ts ⊢
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts ((KeepRegsV.mono (by decide) ku).trans kt))
  refine Mgf.ent1 (by sep_focus) (scratch off c rand msg ha capL capH hf) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 40#64) (BitVec.ofNat 64 c)) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 48#64) (newPtr1 (off+24))) ?_
  refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 56#64) 24#64) ?_
  rw [memRegion_split' (b := (s.sp + 40#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 48#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.PrfMsg24
