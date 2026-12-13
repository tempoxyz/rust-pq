import Harness.Sha2.PrfMsg32Code
import Harness.Sha2.Release
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Sha2.PrfMsg32Core
import Harness.Sha2.PrfWide
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.PrfMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 22000000 in
theorem engine (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (key input : List (BitVec 8))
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
      (memRegion s.sp 72 ∗
       memRegion (s.sp + 96#64) 576 ∗
       (0x1244662#64 ↦ₛ key) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       ((s.sp + 80#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       (out ↦ₛ ((SF.digest (Spec.SHA512.compress (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)) (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input)))).take 32)) ∗
       SF.HeapPost off ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 72 ∗
       memRegion (s.sp + 96#64) 576 ∗
       (0x1244662#64 ↦ₛ key) ∗
       C512.stateMem true 0x2002b0#64 Spec.SHA512.H0 ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       stackFrameAt s.sp 1648 ∗
       ((s.sp + 80#64) ↦₆₄ p) ∗
       (p ↦ₛ input) ∗
       memRegion out 32 ∗
       HeapAt off ∗ F) post := by
  rw [memRegion_split' (b := s.sp) (N := 72) (n := 32) (k := 40)
      (b' := (s.sp + 32#64)) rfl rfl (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 40) (n := 32) (k := 8)
      (b' := (s.sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 96#64)) (N := 576) (n := 128) (k := 448)
      (b' := (s.sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 224#64)) (N := 448) (n := 128) (k := 320)
      (b' := (s.sp + 352#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 352#64)) (N := 320) (n := 64) (k := 256)
      (b' := (s.sp + 416#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 416#64)) (N := 256) (n := 64) (k := 192)
      (b' := (s.sp + 480#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 480#64)) (N := 192) (n := 128) (k := 64)
      (b' := (s.sp + 608#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)] at next ⊢
  rw [memRegion_split' (b := (s.sp + 480#64)) (N := 128) (n := 64) (k := 64)
      (b' := (s.sp + 544#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (work s hms hmc key input p len off hk hl hf hm out
    (memRegion (s.sp + 64#64) 8 ∗ F) target post hpc hrun hal x19 x20 x21 ?_)
  · frame_perm
  intro t tp tr ta ts kt
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts kt)
  refine Mgf.ent1 (A := ((s.sp + 608#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key)) (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input)))))) (by sep_focus)
    (pointsToBytes_entails_memRegion_of_length (SF.enc64_len8 _ (SF.compress_length _ _))) ?_
  refine Mgf.ent1 (A := ((s.sp + 416#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x5c#8 key))))) (by sep_focus)
    (pointsToBytes_entails_memRegion_of_length (SF.enc64_len8 _ (SF.compress_length _ _))) ?_
  refine Mgf.ent1 (A := ((s.sp + 352#64) ↦ₛ (C512.enc64 (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key))))) (by sep_focus)
    (pointsToBytes_entails_memRegion_of_length (SF.enc64_len8 _ (SF.compress_length _ _))) ?_
  refine Mgf.ent1 (A := ((s.sp + 480#64) ↦ₛ (lastBlock (SF.sha512From (Spec.SHA512.compress Spec.SHA512.H0 (mask 0x36#8 key)) 128 input)))) (by sep_focus)
    (pointsToBytes_entails_memRegion_of_length (last_len _ (inner_len _ _))) ?_
  refine Mgf.ent1 (A := ((s.sp + 96#64) ↦ₛ (mask 0x36#8 key))) (by sep_focus)
    (pointsToBytes_entails_memRegion_of_length (mask_len _ hk _)) ?_
  refine Mgf.ent1 (A := ((s.sp + 224#64) ↦ₛ (mask 0x5c#8 key))) (by sep_focus)
    (pointsToBytes_entails_memRegion_of_length (mask_len _ hk _)) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.PrfMsg32
