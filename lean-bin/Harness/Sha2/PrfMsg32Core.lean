import Harness.Sha2.PrfMsg32Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg32Hashes
import Harness.Sha2.PrfMsg32Print
import Harness.Sha2.PrfMsg32Finish
import Harness.Sha2.PrfMsg32PadJoin
import Harness.Sha2.PrfWide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 18000000 in
theorem compute (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (key input : List (BitVec 8))
    (p : BitVec 64) (len off : Nat) (hk : key.length = 32) (hl : input.length = 32+len)
    (hf : off+2048 ≤ 0x1000000) (hm : len < 2^32)
    (out : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223eec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = out)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 len)
    (x21 : s.readReg64 (.gpr 21#5) = 32#64)
    (next : ∀ t : State, t.pc = 0x224010#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = out →
      t.readReg64 (.gpr 20#5) = (s.sp + 480#64) →
      t.readReg64 (.gpr 23#5) = 128#64 → KeepRegsV [19#5, 24#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 352#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)))) ∗
       ((s.sp + 416#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)))) ∗
       ((s.sp + 480#64) ↦ₛ (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input)) ∗
       ((s.sp + 80#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       ((s.sp + 96#64) ↦ₛ (mask 0x36#8 key)) ∗
       ((s.sp + 224#64) ↦ₛ (mask 0x5c#8 key)) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       SF.HeapPost off ∗
       (0x1244662#64 ↦ₛ key) ∗
       memRegion s.sp 32 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((0x1244662#64 ↦ₛ key) ∗
       memRegion s.sp 32 ∗
       memRegion (s.sp + 96#64) 128 ∗
       memRegion (s.sp + 224#64) 128 ∗
       ((s.sp + 80#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       HeapAt off ∗
       memRegion (s.sp + 352#64) 64 ∗
       memRegion (s.sp + 416#64) 64 ∗
       memRegion (s.sp + 480#64) 64 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (pad s key hk (((s.sp + 80#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       HeapAt off ∗
       memRegion (s.sp + 352#64) 64 ∗
       memRegion (s.sp + 416#64) 64 ∗
       memRegion (s.sp + 480#64) 64 ∗ F)
    target post hpc hrun hal ?_)
  · frame_perm
  intro u up ur ua us lr u0 u1 u2 u3 u4 u22 u23 ku
  rw [← us] at u0 u2
  refine Harness.Sha2.Sched.pre_eq ?_ (hashes u hms hmc key input p len off hk hl hf hm
    (memRegion s.sp 32 ∗
       (0x1244662#64 ↦ₛ key) ∗ F) target post up ur ua lr u0 u1 u2 u3 u4 u22 u23
    ((ku.1 20#5 (by decide)).trans x20) ((ku.1 21#5 (by decide)).trans x21) ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts t20 t23 kt
  rw [us] at t20 ts ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ((kt.1 19#5 (by decide)).trans ((ku.1 19#5 (by decide)).trans x19))
    t20 t23 ((KeepRegsV.mono (by decide) ku).trans kt))
  try frame_perm

set_option maxHeartbeats 20000000 in
theorem write (s : State) (hms : MemsetOk) (hmc : MemcpyOk)
    (key input : List (BitVec 8)) (p out : BitVec 64) (off : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224010#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = out)
    (x20 : s.readReg64 (.gpr 20#5) = (s.sp + 480#64))
    (x23 : s.readReg64 (.gpr 23#5) = 128#64)
    (next : ∀ t : State, t.pc = 0x224168#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [24#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 32#64) 32 ∗
       (out ↦ₛ ((SF.digest (Spec.SHA512.compress (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)) (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input)))).take 32)) ∗
       ((s.sp + 416#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)))) ∗
       ((s.sp + 480#64) ↦ₛ (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input))) ∗
       ((s.sp + 608#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)) (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input))))) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       ((s.sp + 352#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)))) ∗
       ((s.sp + 80#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       ((s.sp + 96#64) ↦ₛ (mask 0x36#8 key)) ∗
       ((s.sp + 224#64) ↦ₛ (mask 0x5c#8 key)) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       SF.HeapPost off ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 352#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)))) ∗
       ((s.sp + 416#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)))) ∗
       ((s.sp + 480#64) ↦ₛ (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input)) ∗
       ((s.sp + 80#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       ((s.sp + 96#64) ↦ₛ (mask 0x36#8 key)) ∗
       ((s.sp + 224#64) ↦ₛ (mask 0x5c#8 key)) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       SF.HeapPost off ∗
       memRegion (s.sp + 544#64) 64 ∗
       memRegion (s.sp + 608#64) 64 ∗
       memRegion (s.sp + 32#64) 32 ∗
       memRegion out 32 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (finalize s hms hmc key input
    (((s.sp + 352#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)))) ∗
       ((s.sp + 80#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       ((s.sp + 96#64) ↦ₛ (mask 0x36#8 key)) ∗
       ((s.sp + 224#64) ↦ₛ (mask 0x5c#8 key)) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       SF.HeapPost off ∗
       memRegion (s.sp + 32#64) 32 ∗
       memRegion out 32 ∗ F) target post hpc hrun hal x20 x23 ?_)
  · frame_perm
  intro u up ur ua us ku
  refine Harness.Sha2.Sched.pre_eq ?_ (putDigest u out (Spec.SHA512.compress (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)) (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input))) (SF.compress_length _ _)
    (((s.sp + 416#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)))) ∗
       ((s.sp + 480#64) ↦ₛ (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input))) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       ((s.sp + 352#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)))) ∗
       ((s.sp + 80#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       ((s.sp + 96#64) ↦ₛ (mask 0x36#8 key)) ∗
       ((s.sp + 224#64) ↦ₛ (mask 0x5c#8 key)) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       SF.HeapPost off ∗ F) target post up ur ua
    ((ku.1 19#5 (by decide)).trans x19) ?_)
  · rw [us];frame_perm
  intro t tp tr ta ts kt
  rw [us] at ts ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ((KeepRegsV.mono (by decide) ku).trans kt))
  try frame_perm

set_option maxHeartbeats 12000000 in
theorem work (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (key input : List (BitVec 8))
    (p : BitVec 64) (len off : Nat) (hk : key.length = 32) (hl : input.length = 32+len)
    (hf : off+2048 ≤ 0x1000000) (hm : len < 2^32)
    (out : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223eec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = out)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 len)
    (x21 : s.readReg64 (.gpr 21#5) = 32#64)
    (next : ∀ t : State, t.pc = 0x224168#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [24#5, 25#5, 26#5, 27#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 32#64) 32 ∗
       (out ↦ₛ ((SF.digest (Spec.SHA512.compress (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)) (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input)))).take 32)) ∗
       ((s.sp + 416#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)))) ∗
       ((s.sp + 480#64) ↦ₛ (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input))) ∗
       ((s.sp + 608#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)) (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input))))) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       ((s.sp + 352#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)))) ∗
       ((s.sp + 80#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       ((s.sp + 96#64) ↦ₛ (mask 0x36#8 key)) ∗
       ((s.sp + 224#64) ↦ₛ (mask 0x5c#8 key)) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       SF.HeapPost off ∗
       memRegion s.sp 32 ∗
       (0x1244662#64 ↦ₛ key) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((0x1244662#64 ↦ₛ key) ∗
       memRegion s.sp 32 ∗
       memRegion (s.sp + 96#64) 128 ∗
       memRegion (s.sp + 224#64) 128 ∗
       ((s.sp + 80#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       HeapAt off ∗
       memRegion (s.sp + 352#64) 64 ∗
       memRegion (s.sp + 416#64) 64 ∗
       memRegion (s.sp + 480#64) 64 ∗
       memRegion (s.sp + 544#64) 64 ∗
       memRegion (s.sp + 608#64) 64 ∗
       memRegion (s.sp + 32#64) 32 ∗
       memRegion out 32 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (compute s hms hmc key input p len off hk hl hf hm out
    (memRegion (s.sp + 544#64) 64 ∗
       memRegion (s.sp + 608#64) 64 ∗
       memRegion (s.sp + 32#64) 32 ∗
       memRegion out 32 ∗ F) target post hpc hrun hal x19 x20 x21 ?_)
  · frame_perm
  intro u up ur ua us u19 u20 u23 ku
  rw [← us] at u20
  refine Harness.Sha2.Sched.pre_eq ?_ (write u hms hmc key input p out off (memRegion s.sp 32 ∗
       (0x1244662#64 ↦ₛ key) ∗ F)
    target post up ur ua u19 u20 u23 ?_)
  · rw [us]; frame_perm
  intro t tp tr ta ts kt
  rw [us] at ts ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ((KeepRegsV.mono (by decide) ku).trans kt))
  try frame_perm

end Harness.Sha2.PrfMsg32
