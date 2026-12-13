import Harness.Sha2.FBatch24Code
import Harness.Sha2.FTree
import Harness.Sha2.Kg24Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Sha512CompressOk
import Harness.Sha2.FBatch24Roll
import Harness.Sha2.FBatch24Schedule
import Harness.Sha2.Mgf1Sha512Buf
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.FBatch24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.C512 Harness.Sha2.FTree Harness.Adrs Harness.Sha2.Kg24
arm64_proof_prelude

namespace Reduce

theorem scratch_zero (b : BitVec 64) (ws : List (BitVec 64)) (hw : ws.length = 16) :
    cells (b + 13152#64) 0 (arr ws 0) =
      ((b + 13152#64) ↦ₛ enc64 ws) ∗ ((b + 13280#64) ↦ₛ List.replicate 512 0#8) := by
  show cells (b + 13152#64) 0 ((ws ++ List.replicate 64 0#64).map some) = _
  rw [cells_enc64, enc64_append, enc64_replicate_zero, pointsToBytes_append, enc64_length, hw]
  simp only [Nat.mul_zero, BitVec.add_zero, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd]

theorem scratch_done (b : BitVec 64) (ws : List (BitVec 64)) :
    cells (b + 13152#64) 0 (arr ws 64) = ((b + 13152#64) ↦ₛ enc64 (W ws 64)) := by
  show cells (b + 13152#64) 0 ((W ws 64 ++ List.replicate 0 0#64).map some) = _
  rw [List.replicate_zero, List.append_nil, cells_enc64]
  simp only [Nat.mul_zero, BitVec.add_zero]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem compress (s : State) (d : Info) (hmc : MemcpyOk)
    (m j : Nat) (blk : List (BitVec 8))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x222ce4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = 0#64) (r : Work s d j)
    (next : ∀ t : State, t.pc = 0x222df4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Finish t d m j → RoundState t (rounds (Spec.SHA512.schedule blk) (iv d) 80) →
      t.readReg64 (.gpr 14#5) = (rounds (Spec.SHA512.schedule blk) (iv d) 80).2.1 → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Spilled s.sp d ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 12512#64) 640 ∗
       memRegion (s.sp + 13152#64) 640 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Spilled s.sp d ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 m) ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       memRegion (s.sp + 12512#64) 640 ∗
       ((s.sp + 13152#64) ↦ₛ enc64 (Spec.SHA512.blockWords blk)) ∗
       ((s.sp + 13280#64) ↦ₛ List.replicate 512 0#8) ∗ F) post := by
  let wl := Spec.SHA512.schedule blk
  have hw : wl.length = 80 := by
    change (W (Spec.SHA512.blockWords blk) 64).length = 80
    rw [W_length,blockWords_length]
  have hw' : (enc64 wl).length = 640 := by rw [enc64_length,hw]
  refine C512.pre_eq ?_ (scheduleLoop (s.sp + 13152#64) (Spec.SHA512.blockWords blk) (blockWords_length blk) 64 0 s
    (Spilled s.sp d ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ memRegion (s.sp + 12512#64) 640 ∗ F)
    target post rfl (by decide) hpc hrun hal r.2.2.1 x8 ?_)
  · rw [scratch_zero _ _ (blockWords_length blk)];frame_perm
  intro u up ur ua us cu
  have ru : Work u d j := by
    obtain ⟨x29, x25, x23, x27, x19⟩ := r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [cu.2.1];exact x29
    · rw [(cu.1 25#5 (by decide)),us];exact x25
    · rw [(cu.1 23#5 (by decide)),us];exact x23
    · rw [(cu.1 27#5 (by decide))];exact x27
    · rw [(cu.1 19#5 (by decide))];exact x19
  refine C512.pre_eq ?_ (cpSchedule u d hmc j wl hw
    (Spilled s.sp d ∗
       ((s.sp + 144#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ F) target post up ur ua ru ?_)
  · rw [us,scratch_done]
    rw [← show wl = W (Spec.SHA512.blockWords blk) 64 from rfl];frame_perm
  intro v vp vr va vs rv cv
  refine C512.pre_eq ?_ (roll v d m j wl hw (((s.sp + 13152#64) ↦ₛ enc64 wl) ∗ F)
    target post vp vr va rv ?_)
  · rw [vs,us];frame_perm
  intro t tp tr ta ts ft rt tb ct
  rw [vs,us] at ts ⊢
  dsimp only [wl] at rt tb
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts ft rt tb (ct.trans (cv.trans cu.2.2)))
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 12512#64)) hw') ?_
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 13152#64)) hw') ?_
  exact Entails.of_eq (by frame_perm)

end Reduce

end Harness.Sha2.FBatch24
